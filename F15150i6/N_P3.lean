module

public import F15150i6.Defs
public import F15150i6.N_P2

@[expose] public section

namespace F15150i6

lemma aux_P3_choose2 (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 2
  simp [Nat.descFactorial_succ, Nat.factorial] at h
  nlinarith

lemma aux_P3_choose3 (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  simp [Nat.descFactorial_succ, Nat.factorial] at h
  nlinarith

lemma aux_P3_square (n : ℕ) : n ^ 2 = n + 2 * n.choose 2 := by
  have h := aux_P3_choose2 n
  cases n with
  | zero => simp
  | succ n => simp only [Nat.add_one_sub_one] at h ⊢; nlinarith

theorem incoming_square_bound {m : ℕ} {R : Fin m → Fin m → Prop} (hm : 2 ≤ m)
    (hR : asymmetric R) :
    6 * (∑ v : Fin m, (incoming R v).card ^ 2) ≤ m * (m - 1) * (2 * m - 1) := by
  have h1 := incoming_subsets_bound hR 1
  have h2 := incoming_subsets_bound hR 2
  simp only [Nat.choose_one_right] at h1
  have hs : (∑ v : Fin m, (incoming R v).card ^ 2) =
      (∑ v : Fin m, (incoming R v).card) + 2 * (∑ v : Fin m, (incoming R v).card.choose 2) := by
    simp only [aux_P3_square, Finset.sum_add_distrib, Finset.mul_sum]
  have hc2 := aux_P3_choose2 m
  have hc3 := aux_P3_choose3 m
  have hm1 : m - 1 + 1 = m := by omega
  have hm2 : m - 2 + 2 = m := by omega
  have hm3 : 2 * m - 1 + 1 = 2 * m := by omega
  rw [hs]
  nlinarith

end F15150i6
