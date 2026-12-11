import Target

open Finset

private abbrev Binary := ZMod 2

private theorem binary_cases (c : Binary) : c = 0 ∨ c = 1 := by
  have hc := ZMod.val_lt c
  rcases (show c.val = 0 ∨ c.val = 1 by omega) with h | h
  · exact Or.inl (ZMod.val_injective 2 (by simpa using h))
  · apply Or.inr
    apply ZMod.val_injective 2
    rw [ZMod.val_one_eq_one_mod]
    exact h

private def flat {K : Type} [Field K] [Algebra Binary K] (a : K)
    (V : Submodule Binary K) : Set K := {x | x - a ∈ V}

private abbrev affineParams {K : Type} [Field K] [Algebra Binary K]
    (V : Submodule Binary K) := Module.Dual Binary V × Binary

private def weight {K : Type} [Field K] [Algebra Binary K] {V : Submodule Binary K}
    (p : affineParams V) (v : V) : Binary := p.1 v + p.2

private theorem sum_on_flat {K : Type} [Field K] [Fintype K] [Algebra Binary K]
    (a : K) (V : Submodule Binary K) {M : Type} [AddCommMonoid M] (g : K → M) :
    haveI := Classical.decPred (fun x => x ∈ flat a V)
    haveI := Fintype.ofFinite V
    ∑ x ∈ univ.filter (fun x => x ∈ flat a V), g x = ∑ v : V, g (a + v) := by
  classical
  let := Fintype.ofFinite V
  symm
  refine sum_bij (fun v _ => a + v.val) ?_ ?_ ?_ ?_
  · intro v _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change a + v.val - a ∈ V
    convert v.property using 1
    abel
  · intro v _ w _ h
    exact Subtype.ext (add_left_cancel h)
  · intro x hx
    have hv : x - a ∈ V := (mem_filter.mp hx).2
    refine ⟨⟨x - a, hv⟩, mem_univ _, ?_⟩
    change a + (x - a) = x
    abel
  · intros
    rfl

private theorem weighted_fiber {K : Type} [Field K] [Fintype K] [Algebra Binary K]
    (a : K) (V : Submodule Binary K) (p : affineParams V) (g : K → K)
    (u : V) (hu : weight p u = 1) :
    haveI := Fintype.ofFinite V
    haveI := Classical.decPred (fun x => x ∈ flat (a + u.val) (p.1.ker.map V.subtype))
    (∑ v : V, weight p v • g (a + v.val)) =
      ∑ x ∈ univ.filter (fun x => x ∈ flat (a + u.val) (p.1.ker.map V.subtype)), g x := by
  classical
  let := Fintype.ofFinite V
  have hweight (v : V) : weight p v • g (a + v.val) =
      if weight p v = 1 then g (a + v.val) else 0 := by
    rcases binary_cases (weight p v) with h | h <;> simp [h]
  simp_rw [hweight]
  rw [← sum_filter]
  refine sum_bij (fun v _ => a + v.val) ?_ ?_ ?_ ?_
  · intro v hv
    have hw := (mem_filter.mp hv).2
    have hk : v - u ∈ p.1.ker := by
      change p.1 (v - u) = 0
      unfold weight at hu hw
      rw [map_sub, add_right_cancel (hw.trans hu.symm), sub_self]
    refine mem_filter.mpr ⟨mem_univ _, Submodule.mem_map.mpr ⟨v - u, hk, ?_⟩⟩
    change v.val - u.val = a + v.val - (a + u.val)
    abel
  · intro v _ w _ h
    exact Subtype.ext (add_left_cancel h)
  · intro x hx
    obtain ⟨z, hz, hzEq⟩ := Submodule.mem_map.mp (mem_filter.mp hx).2
    let v := z + u
    have hv : a + v.val = x := by
      change z.val = x - (a + u.val) at hzEq
      change a + (z.val + u.val) = x
      rw [hzEq]
      abel
    refine ⟨v, mem_filter.mpr ⟨mem_univ _, ?_⟩, hv⟩
    change p.1 z = 0 at hz
    simpa [v, weight, map_add, hz] using hu
  · intros
    rfl

private theorem card_flat {K : Type} [Field K] [Fintype K] [Algebra Binary K]
    (a : K) (V : Submodule Binary K) :
    haveI := Classical.decPred (fun x => x ∈ flat a V)
    (univ.filter (fun x => x ∈ flat a V)).card = 2 ^ Module.finrank Binary V := by
  classical
  let := Fintype.ofFinite V
  have hcard := sum_on_flat a V (fun _ => (1 : ℕ))
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at hcard
  have heq : (univ.filter (fun x => x ∈ flat a V)).card = Fintype.card V := by
    exact_mod_cast hcard
  rw [heq, Module.card_eq_pow_finrank (K := Binary), ZMod.card]

private theorem weighted_hyperplane {K : Type} [Field K] [Fintype K] [Algebra Binary K]
    (a : K) (V : Submodule Binary K) (p : affineParams V) (hp : p.1 ≠ 0) :
    ∃ b : K, ∃ U : Submodule Binary K,
      Module.finrank Binary U + 1 = Module.finrank Binary V ∧
      ∀ g : K → K,
        haveI := Fintype.ofFinite V
        haveI := Classical.decPred (fun x => x ∈ flat b U)
        (∑ v : V, weight p v • g (a + v.val)) =
          ∑ x ∈ univ.filter (fun x => x ∈ flat b U), g x := by
  classical
  obtain ⟨u, hu⟩ := LinearMap.surjective hp (1 - p.2)
  have hw : weight p u = 1 := by simp [weight, hu]
  refine ⟨a + u.val, p.1.ker.map V.subtype, ?_, fun g => weighted_fiber a V p g u hw⟩
  rw [Submodule.finrank_map_subtype_eq]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero hp

private theorem centered_sum {K : Type} [Field K] [Fintype K] [CharP K 2]
    [Algebra Binary K] (k : ℕ) (hk : 3 < k) (F : K → K)
    (a b : K) (V : Submodule Binary K) (hV : Module.finrank Binary V = k)
    (hlarge : ∀ a : K, ∀ U : Submodule Binary K, Module.finrank Binary U = k →
      haveI := Classical.decPred (fun x => x ∈ flat a U)
      ∑ x ∈ univ.filter (fun x => x ∈ flat a U), F x ≠ 0)
    (hsmall : ∀ a : K, ∀ U : Submodule Binary K, Module.finrank Binary U = k - 1 →
      haveI := Classical.decPred (fun x => x ∈ flat a U)
      ∑ x ∈ univ.filter (fun x => x ∈ flat a U), F x ≠ 0)
    (p : affineParams V) (hp : p ≠ 0) :
    haveI := Fintype.ofFinite V
    (∑ v : V, weight p v • (F (a + v.val) - b)) ≠ 0 := by
  classical
  let := Fintype.ofFinite V
  have sub_constant (c : K) (U : Submodule Binary K) (hr : 0 < Module.finrank Binary U) :
      ∑ x ∈ univ.filter (fun x => x ∈ flat c U), (F x - b) =
        ∑ x ∈ univ.filter (fun x => x ∈ flat c U), F x := by
    rw [sum_sub_distrib]
    have hzero : (∑ _x ∈ univ.filter (fun x => x ∈ flat c U), b) = 0 := by
      rw [sum_const, card_flat, nsmul_eq_mul, Nat.cast_pow,
        show ((2 : ℕ) : K) = 0 from CharP.cast_eq_zero K 2, zero_pow hr.ne', zero_mul]
    rw [hzero, sub_zero]
  by_cases hz : p.1 = 0
  · have hc : p.2 ≠ 0 := fun h => hp (Prod.ext hz h)
    have hc' := (binary_cases p.2).resolve_left hc
    simp only [weight, hz, LinearMap.zero_apply, hc', zero_add, one_smul]
    rw [← sum_on_flat a V (fun x => F x - b), sub_constant a V (by omega)]
    exact hlarge a V hV
  · obtain ⟨c, U, hU, hsum⟩ := weighted_hyperplane a V p hz
    rw [hsum (fun x => F x - b), sub_constant c U (by omega)]
    exact hsmall c U (by omega)

theorem wishpool_solution : wishpool_target_prop := by
  intro K _ _ _
  let : Algebra Binary K := ZMod.algebra K 2
  dsimp only
  intro n _ k hk _ F hlarge hsmall a V hV
  rintro ⟨b, W, himage⟩
  change Set.image F (flat a V) = flat b W at himage
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  have image_mem (v : V) : F (a + v.val) - b ∈ W := by
    show F (a + v.val) ∈ flat b W
    rw [← himage]
    refine ⟨a + v.val, ?_, rfl⟩
    change a + v.val - a ∈ V
    convert v.property using 1
    abel
  let g (v : V) : W := ⟨F (a + v.val) - b, image_mem v⟩
  have g_surj : Function.Surjective g := by
    intro w
    have hw : b + w.val ∈ flat b W := by
      change b + w.val - b ∈ W
      convert w.property using 1
      abel
    rw [← himage] at hw
    obtain ⟨y, hy, hyEq⟩ := hw
    let v : V := ⟨y - a, hy⟩
    refine ⟨v, Subtype.ext ?_⟩
    have hy' : a + v.val = y := by dsimp [v]; abel
    change F (a + v.val) - b = w.val
    rw [hy', hyEq]
    abel
  let moments : affineParams V →ₗ[Binary] W :=
    { toFun := fun p => ∑ v : V, weight p v • g v
      map_add' := by
        intro p q
        have hw (v : V) : weight (p + q) v = weight p v + weight q v := by
          simp only [weight, Prod.fst_add, Prod.snd_add, LinearMap.add_apply]
          abel
        simp only [hw, add_smul, sum_add_distrib]
      map_smul' := by
        intro c p
        have hw (v : V) : weight (c • p) v = c * weight p v := by
          change c * p.1 v + c * p.2 = c * (p.1 v + p.2)
          exact (mul_add c _ _).symm
        simp only [hw, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have moments_inj : Function.Injective moments := by
    apply moments.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro p hp
    by_contra h
    have hne := centered_sum k hk F a b V hV hlarge hsmall p h
    apply hne
    simpa [moments, g] using congrArg Subtype.val hp
  have hdim := LinearMap.finrank_le_finrank_of_injective moments_inj
  change Module.finrank Binary (Module.Dual Binary V × Binary) ≤ Module.finrank Binary W at hdim
  rw [Module.finrank_prod, Subspace.dual_finrank_eq, Module.finrank_self, hV] at hdim
  have hcard := Fintype.card_le_of_surjective g g_surj
  rw [Module.card_eq_pow_finrank (K := Binary) (V := W),
    Module.card_eq_pow_finrank (K := Binary) (V := V), ZMod.card, hV] at hcard
  have hWle := (Nat.pow_le_pow_iff_right (by decide : (1 : ℕ) < 2)).mp hcard
  omega
