module
public import P.M51492
public import P.M13320
public import P.M33936
public import P.M08224
public import P.M27648
public import P.M55241
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace w439130.w611278

private theorem w043436 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem w801120 : Primrec Nat.factorial := by
  have hf : Primrec₂ fun n a : ℕ => (n + 1) * a :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp .fst (.const 1)) .snd
  refine (Primrec.nat_rec₁ 1 hf).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem w506073 : Primrec w975791 :=
  Primrec.nat_div.comp (Primrec.nat_mul.comp .id (Primrec.nat_add.comp .id (.const 1))) (.const 2)

private theorem w954564 : Primrec w600253 := by
  have h1 : Primrec fun g : ℕ => 2 * (g + 1) ^ 2 * 4 ^ g :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
      (w043436.comp (Primrec.nat_add.comp .id (.const 1)) (.const 2))) (w043436.comp (.const 4) .id)
  have h2 : Primrec fun g : ℕ => 2 + 2 * g ^ 2 * 2 ^ g :=
    Primrec.nat_add.comp (.const 2) (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (.const 2) (w043436.comp .id (.const 2))) (w043436.comp (.const 2) .id))
  exact Primrec.nat_mul.comp h1 (Primrec.nat_add.comp (w043436.comp h2 .id) (.const 1))

private theorem w469182 : Primrec w586235 := by
  have hs : Primrec fun g : ℕ => w975791 g + 1 := Primrec.nat_add.comp w506073 (.const 1)
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
    (w801120.comp hs)) hs) (w043436.comp (.const 2) hs)

private theorem w445110 : Primrec₂ w019719 := by
  have w750152 : Primrec fun p : ℕ × ℕ => p.2 ^ 2 := w043436.comp .snd (.const 2)
  have h1 : Primrec fun p : ℕ × ℕ => 1 + 4 * p.1 * p.2 ^ 2 :=
    Primrec.nat_add.comp (.const 1) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 4) .fst) w750152)
  have h2 : Primrec fun p : ℕ × ℕ => 3 ^ (p.1 + 16 * p.1 * p.2 ^ 2) :=
    w043436.comp (.const 3)
      (Primrec.nat_add.comp .fst (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 16) .fst) w750152))
  have h3 : Primrec fun p : ℕ × ℕ => 48 * 3 ^ (p.1 + 16 * p.1 * p.2 ^ 2) * p.2 ^ 6 * w586235 p.1 :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 48) h2)
      (w043436.comp .snd (.const 6))) (w469182.comp .fst)
  exact Primrec.nat_add.comp h1 h3

theorem w600430 : Computable w945527 :=
  (Primrec.nat_mul.comp (.const 2) (w445110.comp .id w954564)).to_comp.of_eq fun g =>
    (w945527.eq_1 g).symm

theorem w353744 {g M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (hle : w945527 g ≤ M) :
    w045875 g (1 / w600253 g) M := by
  have hD : (0 : ℝ) < w600253 g := by exact_mod_cast w655436 g
  have hL : 2 * w019719 g (w600253 g) ≤ M := (w945527.eq_1 g).symm.trans_le hle
  refine ⟨one_div_pos.mpr hD, hM, h4, fun g' hg' => ?_, w355859 (w655436 g) (by omega),
    w355859 (w655436 g) (by omega)⟩
  refine (w434642 g' hM h4).v034485 (one_div_le_one_div_of_le ?_ ?_)
  · exact_mod_cast w655436 g'
  · exact_mod_cast w485203 hg'

theorem w064469 : ∀ g : ℕ, 2 ≤ g → ∀ M : ℕ, 0 < M → w945527 g ≤ M → 4 ∣ M →
    (∃ T : w651927 g M, T.w882065) ∧ w555918 g M ∧ w306282 g M ∧
      w703035 g M := by
  intro g hg M hM hle h4
  have hL := w353744 hM h4 hle
  have hF : ∀ g' ≤ g, w096935 g' M := fun g' hg' => w298983 (hL.mono hg')
  obtain ⟨hfin, w592256, -, -, w775088⟩ := hF g le_rfl
  exact ⟨w471100 v276569.w775507 v276569.w406444
    v276569.w809632 v276569.w523023 hg hL hF, w592256, w428090 hfin, w775088⟩

end w439130.w611278
