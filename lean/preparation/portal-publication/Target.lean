import Mathlib

def wishpool_target_prop : Prop :=
  ∀ b n : ℕ, 2 ≤ b → 1 ≤ n →
    let d := Nat.gcd (b - 1) n
    let out : Set ℕ :=
      {u | 0 < u ∧ ∃ N : ℕ, 0 < N ∧ n ∣ N ∧ (Nat.digits b N).sum = u}
    (out = {u : ℕ | 0 < u ∧ d ∣ u}) ↔
      ∃ exponents : Fin d → Fin n,
        n ∣ Finset.sum Finset.univ (fun i : Fin d => b ^ (exponents i).val)
