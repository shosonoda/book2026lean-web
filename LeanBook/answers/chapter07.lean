/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/
/-
# 第 7 章　演習問題の解答

第 7 章「生成 AI と進める形式化」の演習問題の解答例です．

**演習 7.1**　説明文には「数列 `s` は収束する」と書かれています．
しかし定義 `Converges` が述べているのは，「どの $\varepsilon > 0$ に対しても，$|s_N - a| < \varepsilon$ となる番号 $N$ が 1 つ存在する」ことです．
収束の定義では，「$N$ 以降のすべての $n$ について」$|s_n - a| < \varepsilon$ でなければなりません．
この定義には `∀ n ≥ N` が欠けています．
たとえば $0, 1, 0, 1, \ldots$ という数列は，この定義では「収束する」ことになります．
定理 `converges_const` は検査を通りますが，証明されているのは，この弱い性質です．

**演習 7.2**　`∀ n ≥ N` を加えます．
-/
import LeanBook.basic.chapter07

namespace Chapter07.Answers

/-- 数列 `s` は収束する． -/
def Converges (s : ℕ → ℝ) : Prop :=
  ∃ a, ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n - a| < ε

/-- 定数列は収束する． -/
theorem converges_const (c : ℝ) : Converges (fun _ => c) :=
  ⟨c, fun ε hε => ⟨0, fun n _ => by simpa using hε⟩⟩

/-
**演習 7.3**　実数の 2 乗は 0 以上なので，`x ^ 2 < 0` を満たす実数 `x` は存在しません．
-/

example : ¬ ∃ x : ℝ, x ^ 2 < 0 := by
  rintro ⟨x, hx⟩
  exact absurd hx (not_lt.mpr (sq_nonneg x))

/-
定理 `strange` の仮定は決して満たされません．
したがって，この定理は中身のない主張であり，`x = 1` について何も述べていません．

**演習 7.4**　仮定のない主張は成り立ちません．
$a = b = -1$ とすると，左辺は $\sqrt{1} = 1$，右辺は $-1$ です．
相加平均と相乗平均の不等式としては，$a \ge 0$ と $b \ge 0$ を仮定します．
両辺を 2 乗した不等式 $ab \le \left(\dfrac{a + b}{2}\right)^2$ に帰着します．
-/

theorem am_gm (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 := by
  have h : a * b ≤ ((a + b) / 2) ^ 2 := by
    nlinarith [sq_nonneg (a - b)]
  calc Real.sqrt (a * b) ≤ Real.sqrt (((a + b) / 2) ^ 2) := Real.sqrt_le_sqrt h
    _ = (a + b) / 2 := Real.sqrt_sq (by positivity)

/-
この証明で仮定 `ha` と `hb` を使っているのは，最後の `positivity` だけです．
実際，Lean の主張としては，$a + b \ge 0$ という弱い仮定でも証明できます．
ただし，$ab < 0$ のとき，左辺の `Real.sqrt (a * b)` は便宜上の値 0 です．
その場合の主張は，相加平均と相乗平均の不等式とは別の内容になります．
この点は第 8 章の演習 8.9 で扱います．

**演習 7.5**　主定理のファイルの最後に，次の 3 行を置きます．
1 行目のドキュメントコメントには，`#print axioms` の実際の出力を書きます．

```lean
/-- info: 'isEven_six' depends on axioms: [propext] -/
#guard_msgs in
#print axioms isEven_six
```

出力は，定理と Mathlib のバージョンによって異なります．
最初に `#print axioms isEven_six` だけを書いて，実際の出力を確かめてください．
次に，補題 `isEven_double` の証明を `sorry` に書き換えると，出力に `sorryAx` が加わります．
出力がドキュメントコメントと一致しなくなるので，`lake build` はエラーになります．

**演習 7.6**　定理の選び方によって，解答は異なります．
点検では，とくに次の点を確かめてください．
主張に割り算，平方根，微分，積分，無限和が現れる場合に，それらが意味をもつための仮定を書いたか．
量化子の順序が，紙の上の主張と一致しているか．
仮定をすべて満たす具体例を，1 つ挙げられるか．
-/

end Chapter07.Answers
