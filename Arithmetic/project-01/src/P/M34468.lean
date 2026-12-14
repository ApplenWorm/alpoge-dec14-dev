import Mathlib
import P.M98554
import P.M91288
import P.M36872

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w772494

open Polynomial WeierstrassCurve.Affine w733392.w556726.U

noncomputable section

example (l : ℂ) (P : (w651222 l).toAffine.Point) : ((w651222 l).toAffine⁄ℂ).Point := P

theorem w986343 (l : ℂ) (T : (w651222 l).toAffine.Point) : w733392.V.w910061 l ℂ T = T := by
  rcases T with _ | ⟨x, y, h⟩ <;> rfl

section w760293

variable (l : ℂ) (L : PeriodPair)

theorem w956148 (w081924 : ∀ a b : ℂ, w582343 L (v150566 l) (w651222 l) (a + b) =
      w582343 L (v150566 l) (w651222 l) a + w582343 L (v150566 l) (w651222 l) b) (a b : ℂ) :
    w582343 L (v150566 l) (w651222 l) (a - b) = w582343 L (v150566 l) (w651222 l) a - w582343 L (v150566 l) (w651222 l) b := by
  have := w081924 (a - b) b
  rw [sub_add_cancel] at this
  rw [this]; abel

theorem w033038 (w441061 : ∀ z : ℂ, w582343 L (v150566 l) (w651222 l) z = 0 ↔ z ∈ L.lattice) (z : ℂ)
    (hz : z ∉ L.lattice) :
    ∃ h : (w651222 l).toAffine.Nonsingular (w229205 L (v150566 l) z) (w904413 L z),
      w582343 L (v150566 l) (w651222 l) z = .some _ _ h := by
  have w713276 : w582343 L (v150566 l) (w651222 l) z ≠ 0 := fun h0 => hz ((w441061 z).mp h0)
  unfold w582343 at w713276 ⊢
  split_ifs at w713276 ⊢ with hc
  · exact ⟨hc.2, rfl⟩
  · exact absurd rfl w713276

theorem w201180 (w441061 : ∀ z : ℂ, w582343 L (v150566 l) (w651222 l) z = 0 ↔ z ∈ L.lattice) (z : ℂ)
    (hz : z ∉ L.lattice) : w972207 (w582343 L (v150566 l) (w651222 l) z) = w229205 L (v150566 l) z ∧
      w733392.V.w281531 (w582343 L (v150566 l) (w651222 l) z) = w904413 L z := by
  obtain ⟨h, e⟩ := w033038 l L w441061 z hz
  rw [e]; exact ⟨rfl, rfl⟩

theorem w258142 (w : ℂ) (hw : w ∈ L.lattice) : PeriodPair.derivWeierstrassP L (w / 2) = 0 := by
  have h1 := PeriodPair.derivWeierstrassP_sub_coe L (w / 2) ⟨w, hw⟩
  have h2 := PeriodPair.derivWeierstrassP_neg L (w / 2)
  have e : w / 2 - w = -(w / 2) := by ring
  simp only at h1
  rw [e, h2] at h1
  linear_combination -h1 / 2

theorem w258198 (x : ℂ) (h : (w651222 l).toAffine.Nonsingular x 0) :
    x * (x - 1) * (x - l) = 0 ∧ 3 * x ^ 2 - 2 * (1 + l) * x + l ≠ 0 := by
  rw [nonsingular_iff'] at h
  obtain ⟨he, hn⟩ := h
  rw [equation_iff] at he
  simp only [w651222, v150566] at he hn
  refine ⟨by linear_combination -he, ?_⟩
  rcases hn with hn | hn
  · intro h0; apply hn; linear_combination -h0
  · simp at hn

theorem w711489 (w081924 : ∀ a b : ℂ, w582343 L (v150566 l) (w651222 l) (a + b) =
      w582343 L (v150566 l) (w651222 l) a + w582343 L (v150566 l) (w651222 l) b)
    (w441061 : ∀ z : ℂ, w582343 L (v150566 l) (w651222 l) z = 0 ↔ z ∈ L.lattice) : l ≠ 0 ∧ l ≠ 1 := by
  have w755921 : ∀ a b : ℚ, (a.den = 1 → False) ∨ (b.den = 1 → False) →
      ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) ∉ L.lattice := by
    intro a b hab hm
    rw [PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice] at hm
    rcases hab with h | h
    · exact h hm.1
    · exact h hm.2
  have hden : ((1 : ℚ) / 2).den = 1 → False := by norm_num
  have w594804 : ((-1 : ℚ) / 2).den = 1 → False := by norm_num
  have w567160 : ((0 : ℚ)).den = 1 := rfl
  set u1 : ℂ := ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂
  set w780697 : ℂ := ((0 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂
  set w991243 : ℂ := ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂
  have n1 : u1 ∉ L.lattice := w755921 _ _ (Or.inl hden)
  have w570428 : w780697 ∉ L.lattice := w755921 _ _ (Or.inr hden)
  have w074350 : w991243 ∉ L.lattice := w755921 _ _ (Or.inl hden)
  have w714907 : u1 - w780697 ∉ L.lattice := by
    have := w755921 (1 / 2) (-1 / 2) (Or.inl hden); intro hm; apply this; convert hm using 1
    simp only [u1, w780697]; push_cast; ring
  have w098115 : u1 - w991243 ∉ L.lattice := by
    have := w755921 0 (-1 / 2) (Or.inr w594804); intro hm; apply this; convert hm using 1
    simp only [u1, w991243]; push_cast; ring
  have w431165 : w780697 - w991243 ∉ L.lattice := by
    have := w755921 (-1 / 2) 0 (Or.inl w594804); intro hm; apply this; convert hm using 1
    simp only [w780697, w991243]; push_cast; ring
  have w253539 : ∀ u : ℂ, u ∉ L.lattice → (∃ w ∈ L.lattice, u = w / 2) → w904413 L u = 0 := by
    rintro u - ⟨w, hw, rfl⟩
    simp [w904413, w258142 L w hw]
  have w780557 : ∃ w ∈ L.lattice, u1 = w / 2 := ⟨L.ω₁, L.ω₁_mem_lattice, by simp [u1]; ring⟩
  have w100606 : ∃ w ∈ L.lattice, w780697 = w / 2 := ⟨L.ω₂, L.ω₂_mem_lattice, by simp [w780697]; ring⟩
  have w237472 : ∃ w ∈ L.lattice, w991243 = w / 2 :=
    ⟨L.ω₁ + L.ω₂, add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice, by simp [w991243]; ring⟩
  have pt : ∀ u : ℂ, u ∉ L.lattice → (∃ w ∈ L.lattice, u = w / 2) →
      w229205 L (v150566 l) u * (w229205 L (v150566 l) u - 1) * (w229205 L (v150566 l) u - l) = 0 ∧
      3 * w229205 L (v150566 l) u ^ 2 - 2 * (1 + l) * w229205 L (v150566 l) u + l ≠ 0 := by
    intro u hu hw
    obtain ⟨h, -⟩ := w033038 l L w441061 u hu
    rw [w253539 u hu hw] at h
    exact w258198 l _ h
  have dist : ∀ u v : ℂ, u ∉ L.lattice → v ∉ L.lattice → u - v ∉ L.lattice →
      (∃ w ∈ L.lattice, u = w / 2) → (∃ w ∈ L.lattice, v = w / 2) →
      w229205 L (v150566 l) u ≠ w229205 L (v150566 l) v := by
    intro u v hu w573381 huv hwu hwv he
    apply huv
    rw [← w441061, w956148 l L w081924]
    obtain ⟨h1, e1⟩ := w033038 l L w441061 u hu
    obtain ⟨h2, e2⟩ := w033038 l L w441061 v w573381
    rw [e1, e2, sub_eq_zero]
    simp only [w253539 u hu hwu, w253539 v w573381 hwv] at h1 h2 ⊢
    congr 1
  obtain ⟨p1, w087246⟩ := pt u1 n1 w780557
  obtain ⟨p2, w105579⟩ := pt w780697 w570428 w100606
  obtain ⟨w042049, w358612⟩ := pt w991243 w074350 w237472
  have w968166 := dist u1 w780697 n1 w570428 w714907 w780557 w100606
  have w052404 := dist u1 w991243 n1 w074350 w098115 w780557 w237472
  have w065370 := dist w780697 w991243 w570428 w074350 w431165 w100606 w237472
  generalize w229205 L (v150566 l) u1 = x1 at *
  generalize w229205 L (v150566 l) w780697 = w838305 at *
  generalize w229205 L (v150566 l) w991243 = w862646 at *
  constructor
  · rintro rfl
    have c : ∀ x : ℂ, x * (x - 1) * (x - 0) = 0 → 3 * x ^ 2 - 2 * (1 + 0) * x + 0 ≠ 0 → x = 1 := by
      intro x hx hx'
      rcases mul_eq_zero.mp hx with hx | hx
      · rcases mul_eq_zero.mp hx with hx | hx
        · exact absurd (by rw [hx]; ring) hx'
        · linear_combination hx
      · exact absurd (by rw [sub_zero] at hx; rw [hx]; ring) hx'
    exact w968166 ((c x1 p1 w087246).trans (c w838305 p2 w105579).symm)
  · rintro rfl
    have c : ∀ x : ℂ, x * (x - 1) * (x - 1) = 0 → 3 * x ^ 2 - 2 * (1 + 1) * x + 1 ≠ 0 → x = 0 := by
      intro x hx hx'
      rcases mul_eq_zero.mp hx with hx | hx
      · rcases mul_eq_zero.mp hx with hx | hx
        · exact hx
        · exact absurd (by rw [sub_eq_zero.mp hx]; ring) hx'
      · exact absurd (by rw [sub_eq_zero.mp hx]; ring) hx'
    exact w968166 ((c x1 p1 w087246).trans (c w838305 p2 w105579).symm)

def w447192 (w081924 : ∀ a b : ℂ, w582343 L (v150566 l) (w651222 l) (a + b) =
      w582343 L (v150566 l) (w651222 l) a + w582343 L (v150566 l) (w651222 l) b) : ℂ →+ (w651222 l).toAffine.Point :=
  AddMonoidHom.mk' (w582343 L (v150566 l) (w651222 l)) w081924

variable (L' : PeriodPair)

theorem w033297 (w081924 : ∀ a b : ℂ, w582343 L (v150566 l) (w651222 l) (a + b) =
      w582343 L (v150566 l) (w651222 l) a + w582343 L (v150566 l) (w651222 l) b) :
    w711415 L L' (v150566 l) (w651222 l) = L'.lattice.toAddSubgroup.map (w447192 l L w081924) := by
  unfold w711415
  have : w582343 L (v150566 l) (w651222 l) '' (L'.lattice : Set ℂ) =
      ((L'.lattice.toAddSubgroup.map (w447192 l L w081924) : AddSubgroup _) : Set _) := by
    rw [AddSubgroup.coe_map]; rfl
  rw [this, AddSubgroup.closure_eq]

theorem w226711 (w081924 : ∀ a b : ℂ, w582343 L (v150566 l) (w651222 l) (a + b) =
      w582343 L (v150566 l) (w651222 l) a + w582343 L (v150566 l) (w651222 l) b) (T : (w651222 l).toAffine.Point) :
    T ∈ w711415 L L' (v150566 l) (w651222 l) ↔ ∃ w ∈ L'.lattice, w582343 L (v150566 l) (w651222 l) w = T := by
  rw [w033297 l L L' w081924, AddSubgroup.mem_map]
  rfl

theorem w184438 (w257914 : L.lattice ≤ L'.lattice) :
    ∃ d : ℕ, 0 < d ∧ ∀ w ∈ L'.lattice, (d : ℂ) * w ∈ L.lattice := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (w257914 L.ω₁_mem_lattice)
  obtain ⟨c, e, hce⟩ := PeriodPair.mem_lattice.mp (w257914 L.ω₂_mem_lattice)
  set M : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, e]
  have h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂ := by simp [M, hab]
  have h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂ := by simp [M, hce]
  have hd := w783438 L L' M h0 h1
  have hm := w576069 L L' M h0 h1 1 one_ne_zero M (fun i j => by simp)
  refine ⟨M.det.natAbs, Int.natAbs_pos.mpr hd, fun w hw => ?_⟩
  have := hm w hw
  rw [one_mul] at this
  rcases Int.natAbs_eq M.det with h | h
  · have e1 : ((M.det.natAbs : ℕ) : ℂ) = ((M.det : ℤ) : ℂ) := by
      rw [← Int.cast_natCast]; congr 1; omega
    rw [e1]; exact this
  · have e1 : ((M.det.natAbs : ℕ) : ℂ) = -((M.det : ℤ) : ℂ) := by
      rw [← Int.cast_natCast, ← Int.cast_neg]; congr 1; omega
    rw [e1, neg_mul]; exact L.lattice.neg_mem this

theorem w183808 (w081924 : ∀ a b : ℂ, w582343 L (v150566 l) (w651222 l) (a + b) =
      w582343 L (v150566 l) (w651222 l) a + w582343 L (v150566 l) (w651222 l) b)
    (w441061 : ∀ z : ℂ, w582343 L (v150566 l) (w651222 l) z = 0 ↔ z ∈ L.lattice) (a b : ℂ) :
    w582343 L (v150566 l) (w651222 l) a = w582343 L (v150566 l) (w651222 l) b ↔ a - b ∈ L.lattice := by
  rw [← w441061, w956148 l L w081924, sub_eq_zero]

theorem w357805 (w081924 : ∀ a b : ℂ, w582343 L (v150566 l) (w651222 l) (a + b) =
      w582343 L (v150566 l) (w651222 l) a + w582343 L (v150566 l) (w651222 l) b)
    (w441061 : ∀ z : ℂ, w582343 L (v150566 l) (w651222 l) z = 0 ↔ z ∈ L.lattice) (w257914 : L.lattice ≤ L'.lattice) :
    Finite (w711415 L L' (v150566 l) (w651222 l)) := by
  obtain ⟨d, hd, hdm⟩ := w184438 L L' w257914
  have hsub : (w711415 L L' (v150566 l) (w651222 l) : Set _) ⊆
      (fun p : ℕ × ℕ => w582343 L (v150566 l) (w651222 l) ((p.1 : ℂ) * L'.ω₁ + (p.2 : ℂ) * L'.ω₂)) ''
        ((Finset.range d ×ˢ Finset.range d : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro T hT
    obtain ⟨w, hw, rfl⟩ := (w226711 l L L' w081924 T).mp hT
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
    have hd' : (0 : ℤ) < d := by exact_mod_cast hd
    refine ⟨((m % d).toNat, (n % d).toNat), ?_, ?_⟩
    · simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      have a1 := Int.emod_lt_of_pos m hd'
      have a2 := Int.emod_lt_of_pos n hd'
      have w747348 := Int.emod_nonneg m (show (d : ℤ) ≠ 0 by omega)
      have w583709 := Int.emod_nonneg n (show (d : ℤ) ≠ 0 by omega)
      constructor <;> omega
    · simp only
      rw [w183808 l L w081924 w441061]
      have em : (((m % d).toNat : ℕ) : ℂ) = ((m % d : ℤ) : ℂ) := by
        rw [← Int.cast_natCast]; congr 1; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      have en : (((n % d).toNat : ℕ) : ℂ) = ((n % d : ℤ) : ℂ) := by
        rw [← Int.cast_natCast]; congr 1; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      rw [em, en]
      have := hdm ((-(m / d) : ℤ) * L'.ω₁ + (-(n / d) : ℤ) * L'.ω₂)
        (PeriodPair.mem_lattice.mpr ⟨_, _, rfl⟩)
      convert this using 1
      have hm' : ((m % d : ℤ) : ℂ) = (m : ℂ) - (d : ℂ) * ((m / d : ℤ) : ℂ) := by
        rw [Int.emod_def]; push_cast; ring
      have hn' : ((n % d : ℤ) : ℂ) = (n : ℂ) - (d : ℂ) * ((n / d : ℤ) : ℂ) := by
        rw [Int.emod_def]; push_cast; ring
      rw [hm', hn']; push_cast; ring
  exact Set.finite_coe_iff.mpr (((Finset.range d ×ˢ Finset.range d).finite_toSet.image _).subset hsub)

open Classical in
def rep (T : (w651222 l).toAffine.Point) : ℂ :=
  if h : ∃ w ∈ L'.lattice, w582343 L (v150566 l) (w651222 l) w = T then h.choose else 0

theorem v770712 (w081924 : ∀ a b : ℂ, w582343 L (v150566 l) (w651222 l) (a + b) =
      w582343 L (v150566 l) (w651222 l) a + w582343 L (v150566 l) (w651222 l) b) (T : (w651222 l).toAffine.Point)
    (hT : T ∈ w711415 L L' (v150566 l) (w651222 l)) :
    rep l L L' T ∈ L'.lattice ∧ w582343 L (v150566 l) (w651222 l) (rep l L L' T) = T := by
  have h := (w226711 l L L' w081924 T).mp hT
  unfold rep
  rw [dif_pos h]
  exact h.choose_spec

theorem w036797 (w081924 : ∀ a b : ℂ, w582343 L (v150566 l) (w651222 l) (a + b) =
      w582343 L (v150566 l) (w651222 l) a + w582343 L (v150566 l) (w651222 l) b)
    (w441061 : ∀ z : ℂ, w582343 L (v150566 l) (w651222 l) z = 0 ↔ z ∈ L.lattice) (w257914 : L.lattice ≤ L'.lattice)
    (hfin : (w711415 L L' (v150566 l) (w651222 l) : Set (w651222 l).toAffine.Point).Finite)
    (F : ℂ → ℂ) (a : ℂ) (hF : HasSum (fun w : L'.lattice => F w) a) :
    a = ∑ T ∈ hfin.toFinset, ∑' u : L.lattice, F (rep l L L' T + u) := by
  classical
  have h1 := hF.tsum_fiberwise (fun w : L'.lattice => w582343 L (v150566 l) (w651222 l) w)
  have hG : ∀ T, (∑' b : (fun w : L'.lattice => w582343 L (v150566 l) (w651222 l) w) ⁻¹' {T}, F b) =
      if T ∈ w711415 L L' (v150566 l) (w651222 l) then ∑' u : L.lattice, F (rep l L L' T + u) else 0 := by
    intro T
    split_ifs with hT
    · obtain ⟨hw, hψ⟩ := v770712 l L L' w081924 T hT
      let e : L.lattice ≃ ((fun w : L'.lattice => w582343 L (v150566 l) (w651222 l) w) ⁻¹' {T}) :=
        { toFun := fun u => ⟨⟨rep l L L' T + u, L'.lattice.add_mem hw (w257914 u.2)⟩, by
              simp only [Set.mem_preimage, Set.mem_singleton_iff]
              rw [w081924, hψ, (w441061 _).mpr u.2, add_zero]⟩
          invFun := fun b => ⟨(b : ℂ) - rep l L L' T, by
              rw [← w183808 l L w081924 w441061, hψ]
              exact b.2⟩
          left_inv := fun u => by ext; simp
          right_inv := fun b => by ext; simp }
      rw [← e.tsum_eq]
      rfl
    · have : IsEmpty ((fun w : L'.lattice => w582343 L (v150566 l) (w651222 l) w) ⁻¹' {T}) :=
        ⟨fun b => hT ((w226711 l L L' w081924 T).mpr ⟨b.1.1, b.1.2, b.2⟩)⟩
      exact tsum_empty
  have h2 : HasSum (fun T => if T ∈ w711415 L L' (v150566 l) (w651222 l) then
      ∑' u : L.lattice, F (rep l L L' T + u) else 0) a := by
    have w990265 : (fun T => if T ∈ w711415 L L' (v150566 l) (w651222 l) then
        ∑' u : L.lattice, F (rep l L L' T + u) else 0) =
        fun c => ∑' b : (fun w : L'.lattice => w582343 L (v150566 l) (w651222 l) w) ⁻¹' {c}, F b :=
      funext fun T => (hG T).symm
    rw [w990265]; exact h1
  have h3 : HasSum (fun T =>
      if T ∈ w711415 L L' (v150566 l) (w651222 l) then ∑' u : L.lattice, F (rep l L L' T + u) else 0)
      (∑ T ∈ hfin.toFinset, if T ∈ w711415 L L' (v150566 l) (w651222 l) then
        ∑' u : L.lattice, F (rep l L L' T + u) else 0) :=
    hasSum_sum_of_ne_finset_zero (fun T hT => by rw [if_neg]; simpa using hT)
  rw [h2.unique h3]
  apply Finset.sum_congr rfl
  intro T hT
  rw [if_pos (by simpa using hT)]

omit L' in
theorem w553478 (z w : ℂ) :
    ∑' u : L.lattice, (1 / (z - (w + u)) ^ 2 - 1 / (w + u) ^ 2) =
      PeriodPair.weierstrassP L (z - w) - PeriodPair.weierstrassP L w := by
  have h1 := L.hasSum_weierstrassP (z - w)
  have h2 := L.hasSum_weierstrassP (-w)
  have h3 := h1.sub h2
  rw [PeriodPair.weierstrassP_neg] at h3
  have w990265 : (fun u : L.lattice => (1 / (z - (w + u)) ^ 2 - 1 / (w + u) ^ 2)) =
      fun b : L.lattice => 1 / (z - w - b) ^ 2 - 1 / (b : ℂ) ^ 2 - (1 / (-w - b) ^ 2 - 1 / (b : ℂ) ^ 2) := by
    funext u
    have e1 : z - (w + u) = z - w - u := by ring
    have e2 : (w + (u : ℂ)) ^ 2 = (-w - u) ^ 2 := by ring
    rw [e1, e2]
    ring
  rw [w990265]
  exact h3.tsum_eq

omit L' in
theorem w491934 (z w : ℂ) :
    ∑' u : L.lattice, (-2 / (z - (w + u)) ^ 3) = PeriodPair.derivWeierstrassP L (z - w) := by
  have h1 := L.hasSum_derivWeierstrassP (z - w)
  have w990265 : (fun u : L.lattice => (-2 / (z - (w + u)) ^ 3)) =
      fun b : L.lattice => -2 / (z - w - b) ^ 3 := by
    funext u; rw [sub_sub]
  rw [w990265]
  exact h1.tsum_eq

end w760293

end

end w733392.w556726.w772494
