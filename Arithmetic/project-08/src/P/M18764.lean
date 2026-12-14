module

public import P.M15783
public import P.M50951
import P.M13905

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace w357961
open w903466
namespace w904492
namespace w942256
open v747052 v747052.Sub
variable {K : Type} [Field K] {M N : w322504.{0} K} {k k' : ℕ}

theorem w550002 {D : v999155 M k} {D' : v999155 M k'} {e : Fin k ↪ Fin k'} {q : Fin k → ℤ}
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).v933416 (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (hR : ∀ v, (D'.R (e v) : ℤ) = D.R v + q v)
    (w221876 : ∀ w ∉ Set.range e, D'.R w = 0) (n : ℕ) : D'.w915440 n = D.w915440 n := by
  have node : ∀ v, v762676 (D'.g (e v)) (w501155 D' (e v)) n = v762676 (D.g v) (w501155 D v) n := fun v => by
    obtain ⟨c, hc⟩ := hg v
    have cast : (D'.R (e v) : ℝ) = D.R v + q v := by exact_mod_cast hR v
    have steps : w501155 D' (e v) = w501155 D v := funext fun j => by
      rw [w501155, w501155, hz, w560912.w328518, cast, sub_right_comm, add_sub_cancel_right]
    rw [steps, w448456 (D.det v) (D'.det _) hc (w633216 D v)]
  have free : ∀ w ∉ Set.range e, v762676 (D'.g w) (w501155 D' w) n = ⊤ := fun w hw =>
    w594276 (D'.det w) (fun j => by rw [w501155, h0 w hw, w221876 w hw]; exact w560912.w747297 (by simp)) n
  refine le_antisymm (le_iInf fun v => iInf_le_of_le (e v) (node v).le) (le_iInf fun w => ?_)
  by_cases hw : w ∈ Set.range e
  · obtain ⟨v, rfl⟩ := hw
    exact iInf_le_of_le v (node v).ge
  · exact le_top.trans (free w hw).ge

theorem w862114 {D D' : v999155 M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (n : ℕ) : D'.w915440 n = (D.w915440 n).map (w741098 (γ : Matrix (Fin 2) (Fin 2) K) n) := by
  rw [w151658.w833791, v999155.w915440, v999155.w915440, w322504.v693648]
  refine iInf_congr fun v => ?_
  rw [← w151658.w833791, Sub.v708928, hg, hz, hR, w582074]

theorem w877383 {φ : M.tov747052.Hom N.tov747052} (hφ : w322504.w289513 φ) {D : v999155 M k} {D' : v999155 N k} (hg : D'.g = D.g)
    (hz : ∀ v a, (D'.z v).step a = φ.app Unit ((D.z v).step a)) (hR : D'.R = D.R) (e e' : ℕ) :
    D'.w977455 e e' = φ.app _ (D.w977455 e e') := by
  have w868153 : ∀ n, D'.w915440 n = φ.app _ (D.w915440 n) := fun n => by
    rw [v999155.w915440, v999155.w915440, hφ.w033042]
    refine iInf_congr fun v => ?_
    rw [φ.w169061, hg, hR, w264436, w264436, hφ.w033042]
    exact congrArg _ (iInf_congr fun j => by rw [hz]; exact (φ.w884161 _ _).symm)
  have w106245 : ∀ n n', D'.w643321 n n' = φ.app _ (D.w643321 n n') := fun n n' => by
    rw [v999155.w643321, v999155.w643321, hφ.w962411]
    exact iSup_congr fun i => by rw [φ.w169061, w868153]
  have range : D'.w492462 = D.w492462 := by rw [v999155.w492462, hR, v999155.w492462]
  have w524508 : D'.w524508 = D.w524508 := by rw [v999155.w524508, hg, hR, v999155.w524508]
  rw [v999155.w977455, v999155.w977455, φ.w884161, ← w106245, range, w524508]

theorem w582610 {f : M.tov747052.w775052} {D D' : v999155 M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).v945542 f ≤ (D'.z v).step a) (n : ℕ) : (D.w915440 n).v945542 f ≤ D'.w915440 n := by
  refine w457725.2 fun x hx => w176946.2 fun v => ?_
  obtain ⟨y, hy, rfl⟩ := w176946.1 hx v
  refine ⟨fun j => f.1 (y j), (w380618 _ _).2 fun j => ?_, by rw [hg, w552759]⟩
  rw [w501155, hR]
  exact hz v _ ⟨_, (w380618 _ _).1 hy j, rfl⟩

def w797198 (f : M.tov747052.w775052) (𝔟 : w657597 M) : w657597 M :=
  ⟨fun e => (𝔟.b e).w884235 f, fun α β e h => Sub.ext fun x => by
    rw [v205885, w100211, w100211, ← 𝔟.sat α β e h, v205885, w552759]⟩

theorem w909469 {f : M.tov747052.w775052} {𝔟 w359321 : w657597 M} (h : ∀ e, (𝔟.b e).v945542 f ≤ w359321.b e) (p : K × K) :
    (𝔟.v892529 p).v945542 f ≤ w359321.v892529 p := by
  rw [w657597.v892529, w322504.w989222]
  exact iSup_mono fun e => (w312588 f _ _).trans_le (Sub.v146988 _ (h e))

theorem w971757 (γ : GL (Fin 2) K) {𝔟 w359321 : w657597 M} : 𝔟.w091073 γ ≤ w359321 ↔ 𝔟 ≤ w359321.w091073 γ⁻¹ :=
  forall_congr' fun e => w122697.trans (by
    change _ ↔ _ ≤ (w359321.b e).map _
    rw [w151658.w833791, inv_inv])

variable [Infinite K]

theorem w370180 {D : v999155 M k} {D' : v999155 M k'} {q : ℤ} (hG : ∀ n, D'.w915440 n = D.w915440 n)
    (hR : (D'.w492462 : ℤ) = D.w492462 + q) (a : ℝ) : D'.v565840.step (a + q) = D.v565840.step a := by
  have idx : D'.v498322 (a + q) = D.v498322 a := by
    rw [v999155.v498322, v999155.v498322, hR, Int.ceil_add_intCast, add_sub_add_right_eq_sub]
  change D'.w629235 (D'.v498322 (a + q)) = D.w629235 (D.v498322 a)
  rw [idx, w169409 (hG _)]

theorem w387875 {D D' : v999155 M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (e : ℕ) : D'.w629235 e = (D.w629235 e).w091073 γ := by
  refine eq_of_forall_ge_iff fun 𝔟 => ?_
  rw [w971757, w757192, w757192, w862114 γ hg hz hR, w122697]
  change _ ↔ _ ≤ (𝔟.b e).map _
  rw [w151658.w833791, inv_inv]

theorem w852769 {f : M.tov747052.w775052} {D D' : v999155 M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).v945542 f ≤ (D'.z v).step a) (e e' : ℕ) :
    (D.w977455 e e').v945542 f ≤ D'.w977455 e e' :=
  (w702029 f).l_le (D.w134299 (𝔟 := w797198 f (D'.w629235 e))
    ((w702029 f).le_u ((w582610 hg hR hz e).trans (D'.w194391 le_rfl))) e')

theorem w564458 {f : M.tov747052.w775052} {D D' : v999155 M k} (hg : D'.g = D.g)
    (hz : ∀ v a, ((D.z v).step a).v945542 f ≤ (D'.z v).step a) (a : ℝ) (e : ℕ) :
    ((D.v565840.step a).b e).v945542 f ≤ (D'.v565840.step a).b e := by
  obtain ⟨R, h, h'⟩ := w532006 D D'
  rw [← w786522 D R h, ← w786522 D' R h']
  exact w852769 (D := w669143 D R h) (D' := w669143 D' R h') hg rfl hz _ e

end w942256
end w904492
end w357961
