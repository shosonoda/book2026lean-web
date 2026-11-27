/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/
/-
# 第 0 章　演習問題の解答

第 0 章「導入」の演習問題の解答例です．
解答は一例です．
検査を通る証明は，ほかにもあります．

**演習 0.1**　Lean 4 Web（<https://live.lean-lang.org/>）に `IsEven` と `six_is_even` を入力します．
`theorem` の行の末尾にカーソルを置くと，Infoview に `⊢ IsEven 6` と表示されます．
`have` の行の末尾に置くと，`six_eq : 6 = 2 * 3` が `⊢` の上に加わります．
`exact` の行の末尾に置くと，「No goals」と表示されます．

**演習 0.2**　$8 = 2 \cdot 4$ なので，証拠として `4` を与えます．
-/
import LeanBook.basic.chapter00

namespace Chapter00.Answers

theorem eight_is_even : IsEven 8 := by
  -- 8 = 2 * 4 が成り立つ．
  have eight_eq : 8 = 2 * 4 := by norm_num
  -- したがって，k = 4 が求める自然数である．
  exact ⟨4, eight_eq⟩

/-
証明項で書けば，次のとおりです．
-/

example : IsEven 8 :=
  ⟨4, rfl⟩

/-
**演習 0.3**　証明図は次のとおりです．
仮定 $P \land Q$ から $(\land E_1)$ で $P$ を取り出し，$(\to I)$ で仮定を含意の左側に移します．

\begin{prooftree}
\AxiomC{}
\RightLabel{$(\mathrm{Hyp})$}
\UnaryInfC{$P \land Q \vdash P \land Q$}
\RightLabel{$(\land E_1)$}
\UnaryInfC{$P \land Q \vdash P$}
\RightLabel{$(\to I)$}
\UnaryInfC{$\vdash P \land Q \to P$}
\end{prooftree}

証明項では，$(\to I)$ が `fun h =>` に，$(\land E_1)$ が `h.1` に対応します．
-/

example (P Q : Prop) : P ∧ Q → P :=
  fun h => h.1

/-
**演習 0.4**　真理値表は次のとおりです．
4 通りのどの割り当てでも，式全体は真になります．

| $P$ | $Q$ | $Q \to P$ | $P \to (Q \to P)$ |
|---|---|---|---|
| 真 | 真 | 真 | 真 |
| 真 | 偽 | 真 | 真 |
| 偽 | 真 | 偽 | 真 |
| 偽 | 偽 | 真 | 真 |

証明図は次のとおりです．
$P$ と $Q$ を順に仮定し，仮定の中の $P$ をそのまま結論します．

\begin{prooftree}
\AxiomC{}
\RightLabel{$(\mathrm{Hyp})$}
\UnaryInfC{$P, Q \vdash P$}
\RightLabel{$(\to I)$}
\UnaryInfC{$P \vdash Q \to P$}
\RightLabel{$(\to I)$}
\UnaryInfC{$\vdash P \to (Q \to P)$}
\end{prooftree}

真理値表では，$P$ と $Q$ に真偽を割り当て，すべての場合について式の値を計算しました．
これは意味論の側の作業です．
証明図では，命題に真偽を割り当てていません．
3 つの段のそれぞれが推論規則の形に一致していることを確かめただけです．
これは構文論の側の作業です．
Lean が検査するのは，証明図のほうです．
-/

example (P Q : Prop) : P → (Q → P) :=
  fun hP _ => hP

end Chapter00.Answers
