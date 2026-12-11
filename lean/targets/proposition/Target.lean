import Mathlib

-- Source (Lemma 1): Q(x) = 3(x^3 - x).
def oudraQ (x : ℤ) : ℤ := 3 * (x ^ 3 - x)

-- Source (Lemma 1): t = (M/3)^{1/3}, H(M) = floor(t + 1/(3t)).
noncomputable def oudraH (M : ℕ) : ℤ :=
  ⌊((M : ℝ) / 3) ^ ((1 : ℝ) / 3) + 1 / (3 * ((M : ℝ) / 3) ^ ((1 : ℝ) / 3))⌋

def wishpool_target_prop : Prop :=
  ∀ M : ℕ, 1 ≤ M →
    IsGreatest {m : ℤ | 1 ≤ m ∧ oudraQ m ≤ (M : ℤ)} (oudraH M) ∧
    oudraQ (oudraH M) ≤ (M : ℤ) ∧ (M : ℤ) < oudraQ (oudraH M + 1)
