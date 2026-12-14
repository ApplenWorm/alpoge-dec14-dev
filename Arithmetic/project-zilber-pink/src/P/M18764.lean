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

private theorem w981011 {f : M.tov747052.w775052} {J : Type} [Fintype J] {A B : J → M.Sub Unit}
    (h : ∀ j, (A j).v945542 f ≤ B j) : (w264436 A).v945542 f ≤ w264436 B :=
  w457725.2 fun x hx =>
    (w380618 _ _).2 fun j => w457725.1 (h j) (fun _ => x j) ((w380618 _ _).1 hx j)

private theorem w910517 {φ : M.tov747052.Hom N.tov747052} (hφ : w322504.w289513 φ) {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (w264436 A) = w264436 fun j => φ.app Unit (A j) := by
  unfold w264436; rw [hφ.w033042]; exact iInf_congr fun j => φ.w884161 _ _

theorem w550002 {D : v999155 M k} {D' : v999155 M k'} {e : Fin k ↪ Fin k'} {q : Fin k → ℤ}
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).v933416 (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (hR : ∀ v, (D'.R (e v) : ℤ) = D.R v + q v)
    (w221876 : ∀ w ∉ Set.range e, D'.R w = 0) (n : ℕ) : D'.w915440 n = D.w915440 n := by
  have w573381 : ∀ v, v762676 (D'.g (e v)) (w501155 D' (e v)) n = v762676 (D.g v) (w501155 D v) n := fun v => by
    obtain ⟨c, hc⟩ := hg v
    have hl : w501155 D' (e v) = w501155 D v := funext fun j => by
      have : (D'.R (e v) : ℝ) = D.R v + q v := by exact_mod_cast hR v
      simp only [w501155, hz, w560912.w328518, this]; congr 1; ring
    rw [w448456 (D.det v) (D'.det _) hc (w633216 D' _), hl]
  ext x
  simp only [w176946]
  refine ⟨fun h v => w573381 v ▸ h (e v), fun h w => ?_⟩
  by_cases hw : w ∈ Set.range e
  · obtain ⟨v, rfl⟩ := hw
    exact (w573381 v).symm ▸ h v
  · rw [w594276 (D'.det w) fun j => by simp [w501155, h0 w hw, w221876 w hw, w560912.w767154]]
    trivial

theorem w862114 {D D' : v999155 M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (n : ℕ) : D'.w915440 n = (D.w915440 n).map (w741098 (γ : Matrix (Fin 2) (Fin 2) K) n) := by
  simp only [v999155.w915440, hg, hz, hR, w582074, ← Sub.v708928, w151658.w833791 γ,
      w322504.v693648]

theorem w877383 {φ : M.tov747052.Hom N.tov747052} (hφ : w322504.w289513 φ) {D : v999155 M k} {D' : v999155 N k} (hg : D'.g = D.g)
    (hz : ∀ v a, (D'.z v).step a = φ.app Unit ((D.z v).step a)) (hR : D'.R = D.R) (e e' : ℕ) :
    D'.w977455 e e' = φ.app _ (D.w977455 e e') := by
  have hG : ∀ n, D'.w915440 n = φ.app _ (D.w915440 n) := fun n => by
    simp only [v999155.w915440, hφ.w033042, φ.w169061, w910517 hφ, hz, hg, hR]
  have w181890 : D'.w492462 = D.w492462 := by simp only [v999155.w492462, hR]
  have hl : D'.w524508 = D.w524508 := by simp only [v999155.w524508, hg, hR]
  simp only [v999155.w977455]
  rw [w181890, hl]
  simp only [v999155.w643321, hG, φ.w884161, hφ.w962411, φ.w169061]

theorem w582610 {f : M.tov747052.w775052} {D D' : v999155 M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).v945542 f ≤ (D'.z v).step a) (n : ℕ) : (D.w915440 n).v945542 f ≤ D'.w915440 n := by
  simp only [v999155.w915440, hg, hR]
  exact le_iInf fun v => (Sub.w316784 f (iInf_le _ v)).trans <| by
    rw [w312588]; exact v146988 _ (w981011 fun j => hz v _)

def w797198 (f : M.tov747052.w775052) (𝔟 : w657597 M) : w657597 M :=
  ⟨fun e => (𝔟.b e).w884235 f, fun α β e h => Sub.ext fun x => by
    show (fun i => f.1 (v089970 _ (w271316 α β e) x i)) ∈ (𝔟.b (e + 1)).1 ↔ (fun i => f.1 (x i)) ∈ (𝔟.b e).1
    rw [← w552759, ← 𝔟.sat α β e h]; rfl⟩

theorem w909469 {f : M.tov747052.w775052} {𝔟 w359321 : w657597 M} (h : ∀ e, (𝔟.b e).v945542 f ≤ w359321.b e) (p : K × K) :
    (𝔟.v892529 p).v945542 f ≤ w359321.v892529 p := by
  simp only [w657597.v892529, w322504.w989222]
  exact iSup_mono fun e => (w312588 f _ _).trans_le (v146988 _ (h e))

theorem w971757 (γ : GL (Fin 2) K) {𝔟 w359321 : w657597 M} : 𝔟.w091073 γ ≤ w359321 ↔ 𝔟 ≤ w359321.w091073 γ⁻¹ := by
  rw [w657597.v186788, w657597.v186788]
  refine forall_congr' fun e => ?_
  change (𝔟.b e).map _ ≤ _ ↔ _ ≤ (w359321.b e).map _
  rw [w122697, w151658.w833791 γ⁻¹, inv_inv]

variable [Infinite K]

theorem w370180 {D : v999155 M k} {D' : v999155 M k'} {q : ℤ} (hG : ∀ n, D'.w915440 n = D.w915440 n)
    (hR : (D'.w492462 : ℤ) = D.w492462 + q) (a : ℝ) : D'.v565840.step (a + q) = D.v565840.step a := by
  show D'.w629235 (D'.v498322 (a + q)) = D.w629235 (D.v498322 a)
  have : D'.v498322 (a + q) = D.v498322 a := by
    simp only [v999155.v498322, Int.ceil_add_intCast, hR]; congr 1; ring
  rw [this]; exact w169409 (hG _)

theorem w387875 {D D' : v999155 M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (e : ℕ) : D'.w629235 e = (D.w629235 e).w091073 γ := by
  refine le_antisymm (w757192.2 ?_) ((w971757 γ).2 (w757192.2 ?_))
  · rw [w862114 γ hg hz hR]; exact v146988 _ (D.w194391 le_rfl)
  · rw [w862114 (D := D') (D' := D) γ⁻¹ (fun v => by rw [hg, mul_assoc, Units.mul_inv,
      mul_one]) hz.symm hR.symm]
    exact v146988 _ (D'.w194391 le_rfl)

theorem w852769 {f : M.tov747052.w775052} {D D' : v999155 M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).v945542 f ≤ (D'.z v).step a) (e e' : ℕ) :
    (D.w977455 e e').v945542 f ≤ D'.w977455 e e' := by
  have h : D.w629235 e ≤ w797198 f (D'.w629235 e) :=
    w757192.2 ((w702029 f _ _).1 ((w582610 hg hR hz e).trans (D'.w194391 le_rfl)))
  exact (w702029 f _ _).2 (w657597.v186788.1 h e')

theorem w564458 {f : M.tov747052.w775052} {D D' : v999155 M k} (hg : D'.g = D.g)
    (hz : ∀ v a, ((D.z v).step a).v945542 f ≤ (D'.z v).step a) (a : ℝ) (e : ℕ) :
    ((D.v565840.step a).b e).v945542 f ≤ (D'.v565840.step a).b e := by
  obtain ⟨R, h, h'⟩ := w532006 D D'
  rw [← w786522 D R h, ← w786522 D' R h']
  exact w852769 (D := w669143 D R h) (D' := w669143 D' R h') hg rfl hz _ e

end w942256
end w904492
end w357961
