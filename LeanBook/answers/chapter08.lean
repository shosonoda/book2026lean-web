/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/
/-
# 第 8 章　演習問題の解答

第 8 章「高校数学を証明する」の演習問題の解答例です．

**演習 8.1**　$x^2 + x - 6 = (x - 2)(x + 3)$ と因数分解できます．
積が 0 であることは，どちらかの因数が 0 であることと同値です．
-/
import LeanBook.practice.chapter08

namespace Chapter08.Answers

open Real

example (x : ℝ) : x ^ 2 + x - 6 = 0 ↔ x = 2 ∨ x = -3 := by
  have h : x ^ 2 + x - 6 = (x - 2) * (x + 3) := by ring
  rw [h, mul_eq_zero]
  constructor
  · rintro (h | h)
    · left
      linarith
    · right
      linarith
  · rintro (h | h)
    · left
      linarith
    · right
      linarith

/-
**演習 8.2**　$a^2 + b^2 = (a + b)^2 - 2ab$ と書き直してから，仮定を代入します．
-/

example (a b : ℝ) (h₁ : a + b = 3) (h₂ : a * b = 1) : a ^ 2 + b ^ 2 = 7 := by
  have h : a ^ 2 + b ^ 2 = (a + b) ^ 2 - 2 * (a * b) := by ring
  rw [h, h₁, h₂]
  norm_num

/-
**演習 8.3**　平方完成すると $-x^2 + 6x - 5 = 4 - (x - 3)^2$ です．
$x = 3$ で値 4 をとり，どの $x$ でも値は 4 以下です．
`dsimp only` は，関数の適用を計算してゴールを読みやすくします．
-/

example : IsGreatest (Set.range fun x : ℝ => -x ^ 2 + 6 * x - 5) 4 := by
  constructor
  · exact ⟨3, by norm_num⟩
  · rintro y ⟨x, rfl⟩
    dsimp only
    nlinarith [sq_nonneg (x - 3)]

/-
**演習 8.4**　和の最後の項を切り離し，帰納法の仮定で書き換えます．
`push_cast` で型強制を整理すると，残りは有理数の等式になります．
-/

example (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (i : ℚ) ^ 3 = (n * (n + 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-
**演習 8.5**　$n \ge 4$ のとき $2n + 1 \le n^2$ です．
これを使うと，$(n + 1)^2 = n^2 + (2n + 1) \le 2 n^2 \le 2 \cdot 2^n = 2^{n+1}$ です．
-/

example (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 2 * n + 1 ≤ n ^ 2 := by nlinarith
    calc (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
      _ ≤ n ^ 2 + n ^ 2 := by linarith
      _ ≤ 2 ^ n + 2 ^ n := by linarith
      _ = 2 ^ (n + 1) := by ring

/-
**演習 8.6**　$n$ を 3 で割った余りは 0，1，2 のどれかです．
それぞれの場合に，$n^2 = n \cdot n$ の余りを計算します．
`Int.mul_emod` は，積の余りを，余りの積の余りに直す定理です．
-/

example (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [pow_two, Int.mul_emod, h]

/-
**演習 8.7**　$3x = 2x + x$ と分けて，加法定理と 2 倍角の公式を使います．
最後に $\sin^2 x = 1 - \cos^2 x$ で正弦を消去します．
-/

example (x : ℝ) : cos (3 * x) = 4 * cos x ^ 3 - 3 * cos x := by
  have h : sin x ^ 2 = 1 - cos x ^ 2 := by linarith [sin_sq_add_cos_sq x]
  rw [show 3 * x = 2 * x + x by ring, cos_add, cos_two_mul, sin_two_mul]
  have h' : 2 * sin x * cos x * sin x = 2 * cos x * sin x ^ 2 := by ring
  rw [h', h]
  ring

/-
Mathlib には，この公式が `Real.cos_three_mul` として用意されています．
-/

example (x : ℝ) : cos (3 * x) = 4 * cos x ^ 3 - 3 * cos x :=
  cos_three_mul x

/-
**演習 8.8**　`integral_pow` で書き換えると，ゴールは数値の等式 $(2^4 - 0^4)/4 = 4$ になります．
-/

example : ∫ x in (0 : ℝ)..2, x ^ 3 = 4 := by
  rw [integral_pow]
  norm_num

/-
**演習 8.9**　8.10 節の証明のうち，仮定 `ha` と `hb` を使っていたのは，最後の `positivity` だけでした．
そこで必要なのは $\dfrac{a + b}{2} \ge 0$ だけなので，仮定を $a + b \ge 0$ に弱められます．
-/

theorem am_gm' (a b : ℝ) (hab : 0 ≤ a + b) : √(a * b) ≤ (a + b) / 2 := by
  have h : a * b ≤ ((a + b) / 2) ^ 2 := by
    nlinarith [sq_nonneg (a - b)]
  calc √(a * b)
      ≤ √(((a + b) / 2) ^ 2) := Real.sqrt_le_sqrt h
    _ = (a + b) / 2 := Real.sqrt_sq (by linarith)

/-
$a$ と $b$ の一方が負で，$a + b \ge 0$ の場合を考えます．
このとき $ab \le 0$ なので，`√(a * b)` は 0 です．
$ab < 0$ のときの 0 は，便宜上の値です．
したがって，この場合の主張は「$0 \le \dfrac{a + b}{2}$」であり，仮定を言い換えただけの内容になります．
Lean の定理としては正しいのですが，相加平均と相乗平均の不等式としての意味はありません．
-/

end Chapter08.Answers
