import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [CharP K 2],
    let : Algebra (ZMod 2) K := ZMod.algebra K 2
    ∀ n : ℕ, Fintype.card K = 2 ^ n →
    ∀ k : ℕ, 3 < k → k ≤ n →
    ∀ F : K → K,
      let affineFlat (a : K) (V : Submodule (ZMod 2) K) : Set K :=
        {x | x - a ∈ V}
      let sumFree (d : ℕ) : Prop :=
        ∀ (a : K) (V : Submodule (ZMod 2) K), Module.finrank (ZMod 2) V = d →
          let : DecidablePred (fun x : K => x - a ∈ V) := Classical.decPred _
          (Finset.univ.filter (fun x : K => x - a ∈ V)).sum F ≠ 0
      sumFree k → sumFree (k - 1) →
      ∀ (a : K) (V : Submodule (ZMod 2) K), Module.finrank (ZMod 2) V = k →
        ¬ ∃ (b : K) (W : Submodule (ZMod 2) K),
          Set.image F (affineFlat a V) = affineFlat b W
