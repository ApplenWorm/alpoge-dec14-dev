import P.M05687
import P.M86607
import P.M37438
import P.M05700
import P.M01517
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w559729
open Matrix X
abbrev w251587 : Prop := w386815 (w185926 := (w399838.Y.v836415 4)) (Sₜ := w399838.Y.w632472.top) fun {_ _ p _} e => w403676 p e.H e.μ ⊤
theorem w975389 (ty : w372996) (fb : w010274) (w656176 : w186554) : w251587 := w581521.w380013.X.w386815.up ( (w919610 (w745321 ty fb w656176)).mono fun _ ⟨_, h⟩ => h)
theorem w310123 (W : w251587) (w603763 : w300258) : w452787 := w581521.w380013.w786381.up ( W.mono fun {_ _ p _} e W ok M c a ha O _ j φ t N a' ha' κ hκ B _ i ψ β φ' x x' G G' Γ Z
    P l st bi f1 f2 w207706 ⟨φ₁, l₁, b⟩ ⟨φ₀, l₀, b'⟩ u pr z f => by
  intro β₀ ⟨x₂, Y₂, t₂, s⟩
  have o := w990750.w219399 e ha' l₀
  obtain ⟨x₁, Y₁, m₁, t₁, f₁⟩ := W.w924709 o (v592540 W.hp.1 W.hp.2 P) x' z f
  obtain ⟨rfl, rfl⟩ := W.w171833 o (v592540 W.hp.1 W.hp.2 t.1) (w499337 t.1.1 (w049925 pr.up β₀)) (w445489 m₁ β₀ (w487574 _)) (w378780 t₁ β₀ (w487574 _))
    (by rw [← Matrix.map_mul]; exact w384863 f₁ _) (t₂ φ₀).1 (t₂ φ₀) (w359497 (w724033 t.1 s))
  obtain ⟨G₁, b₁, -⟩ := ((W.ch _ _ _ o).2.1 B ψ x₁ P l).1
  rw [← Matrix.map_mul] at s
  have := ok.w399783 M c a ha O j φ t N a' ha' κ hκ φ' (β.comp x) (β.comp x₁) (G.map β) (G₁.map β) ((Y₁ * Γ).map β) f1 f2
    ⟨φ₁, l₁, w529939 b β w207706⟩ ⟨φ₀, l₀, w529939 b₁ β w207706⟩ (w428092 u β)
    (w796729 (w040872 pr.w067924 ((((W.ch _ _ _ o).2.1 B ψ x' P l).2 _ b').2.2 _ _ _ b₁ t₁)) β w207706) (w384863 f₁ β) s
  rw [← bi] at this
  exact ⟨x₁, Y₁, w102200 t₁, fun k q h => w054314 st (w603763 p 0 O φ W.hp.1 t.1 t.2.1).2.2.2.2.2.2.2.1.1 k _ (w820787 β q ▸ this k q h)⟩)
theorem w539511 (W : w251587) (w520074 : w059330) : w732125 := w581521.w380013.w672527.up ( (W.v873474 (w468030 w520074)).mono fun {_ _ p _} e ⟨W, _, w520074⟩ r ok M c a ha a' ha' N κ f f' Γ k k' j d
    ⟨x₂, Y₂, t₂, s⟩ up hk ⟨Z, z, w001209, w512847⟩ w083718 i u π hi hu hπ => by
  obtain ⟨w097175, iA, -, ad⟩ := w520074 r
  obtain ⟨u', π', hu', hπ', pd', -⟩ := ad d j w083718
  obtain rfl : u = u' := Subtype.ext (hu.trans hu'.symm)
  obtain rfl : π = π' := Subtype.ext (hπ.trans hπ'.symm)
  obtain ⟨w456038, w475049⟩ := hk k (Or.inl rfl)
  obtain ⟨k1', w119288⟩ := hk k' (Or.inr rfl)
  obtain ⟨φ₀, l₀⟩ := w990750.w305302 e ha'
  have o := w990750.w219399 e ha' l₀
  have := pd'.2.2.1
  have E := W.w113447 _ _ this pd'.2.2.2.1
  have le : ∀ (v : r.A d) z, v.1 = p * z → Ideal.span {v} ≤ (Ideal.span {(p : r.O)}).comap (r.A d).subtype := fun v z h =>
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton.2 ⟨z, h⟩)
  obtain ⟨Z', hZ'⟩ : ∃ Z' : w295602 _ (r.A d), ∀ c, (Z' c).1 = r.τ.1 ^ j * Z c := ⟨fun c => ⟨_, w097175 (by omega) (w512847 c)⟩, fun _ => rfl⟩
  have e1 : (ex e.H (π • Z') * Γ.map i).map (r.A d).subtype = ex e.H ((p : r.O) • Z) * Γ.map r.ι := by
    rw [Matrix.map_mul, E.w477719, ← hi, show (r.A d).subtype ∘ (π • Z') = (p : r.O) • Z from funext fun c =>
      show π.1 * (Z' c).1 = p * Z c by rw [hπ, hZ', mul_assoc, ← mul_assoc _ _ (Z c), ← mul_pow, Units.inv_mul, one_pow, one_mul]]
    rfl
  obtain ⟨Z₁, z₁, f₁⟩ := E.left (Γ := (k'⁻¹ * Γ * k).map i) (Z := Z') pd'.2.1 (IsAdicComplete.le_jacobson_bot _ pd'.2.2.2.2.1) (w179757 k1' i)
    (w384863 w119288 i) (fun c h => z c fun q => h (Subtype.ext (by rw [hZ', q, mul_zero]; rfl))) (by
      rw [← Matrix.map_mul, mul_assoc k'⁻¹, mul_nonsing_inv_cancel_left _ _ (w433939 k1'), Matrix.map_mul, ← mul_assoc]
      exact w318516 (fun s t h => Subtype.ext ((congrFun₂ e1 s t).trans (w001209 s t h))) (w384863 w475049 i))
  obtain ⟨x', Y, m₁, t₁, f₂⟩ := W.w924709 o pd' (i.comp f') z₁ f₁
  have U := w499337 r.w318654.1.1 (w049925 (w175277 (w860305 k1') up w456038) r.ι)
  have w382967 : ∀ t ev, r.w820043 d t ev → ev.comp (i.comp MvPowerSeries.C) = e.ι := fun t ev h => RingHom.ext fun c =>
    (congrArg ev (Subtype.ext (DFunLike.congr_fun hi (MvPowerSeries.C c)))).trans (h.2.2.1 c (iA d _))
  rw [← hi] at t₂ s U ⊢
  have f₃ := w384863 f₂ (r.A d).subtype
  rw [Matrix.map_mul] at f₃
  obtain ⟨rfl, rfl⟩ := W.w171833 o (v592540 W.hp.1 W.hp.2 r.w318654.1) U (w445489 m₁ _ (le π _ hπ)) (w378780 t₁ _ (le u _ hu)) f₃ (t₂ φ₀).1 (t₂ φ₀)
    (w359497 (w724033 r.w318654.1 s))
  have s' : w760293 e N a a' κ ((r.A d).subtype.comp (i.comp MvPowerSeries.C)) ((r.A d).subtype.comp (i.comp f))
      ((r.A d).subtype.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map (r.A d).subtype) := by rw [Matrix.map_mul]; exact s
  exact ⟨x', Y, m₁, w102200 t₁, s', fun t ev h => ok.w884758 M c a ha a' ha' N κ _ _ _
    (w382967 t ev h ▸ w440814 ev (w093955 _ Subtype.val_injective (w724033 r.w318654.1 s')))⟩)
end w581521.w380013.w559729
