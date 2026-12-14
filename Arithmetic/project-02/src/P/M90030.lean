import P.M15797
import P.M81413
import P.M61021
import P.M42369

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w439130.w705092.w541206.v228379.w938072
open w439130.w705092.w541206

variable {R : Type} [CommRing R] {g : ℕ}

private theorem w672114 {C : w569116 R g} (hC : C.v225906) {j k : ℕ} (hk : 2 * g ≤ k) (hjk : j < k) :
    ∀ n ≤ -(k : ℤ), (C.f j).coeff n = 0 := by
  intro n hn
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = -(l : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [w882896.w118323 hC (w882896.w085664 hC (by omega))]
  split_ifs with h
  · omega
  · rfl

private theorem w143001 {k : ℕ} {x y : R⸨X⸩} (hx : w371391 k x) (hy : ∀ n ≤ -(k : ℤ), y.coeff n = 0) :
    w371391 k (x + y) :=
  ⟨by rw [HahnSeries.coeff_add, hx.1, hy _ le_rfl, add_zero],
   fun n hn => by rw [HahnSeries.coeff_add, hx.2 n hn, hy n hn.le, add_zero]⟩

private theorem w890256 {R' : Type} [CommRing R'] (ρ : R →+* R') {k : ℕ} {x : R⸨X⸩} (hx : w371391 k x) :
    w371391 k (x.map ρ) :=
  ⟨by rw [HahnSeries.map_coeff, hx.1, map_one], fun n hn => by rw [HahnSeries.map_coeff, hx.2 n hn, map_zero]⟩

private theorem w359432 (g : ℕ) : (2 * g).Coprime (2 * g + 1) := by
  have := (Nat.coprime_mul_right_add_right (2 * g) 1 1).2 (Nat.coprime_one_right _)
  rwa [one_mul] at this

private theorem w675345 (g : ℕ) : (4 * g + 2).Coprime (4 * g + 3) := by
  have := (Nat.coprime_mul_right_add_right (4 * g + 2) 1 1).2 (Nat.coprime_one_right _)
  rwa [one_mul, show 4 * g + 2 + 1 = 4 * g + 3 by omega] at this

private theorem w890336 (k : ℕ) : k.Coprime (13 * k + 1) :=
  (Nat.coprime_mul_right_add_right k 1 13).2 (Nat.coprime_one_right _)

private theorem w143422 (hg : 0 < g) : (2 * g - 1) * (2 * g + 1) = 4 * g ^ 2 - 1 := by
  have h1 : 1 ≤ 2 * g := by omega
  have h2 : 1 ≤ 4 * g ^ 2 := by nlinarith
  zify [h1, h2]
  ring

private theorem w228077 (hg : 0 < g) : 0 < 4 * g ^ 2 - 1 := by
  have : 4 ≤ 4 * g ^ 2 := by nlinarith
  omega

private theorem w648407 (hg : 0 < g) : (4 * g + 2 - 1) * (4 * g + 3) < 13 * (4 * g ^ 2 - 1) + 1 := by
  have h2 : 1 ≤ 4 * g ^ 2 := by nlinarith
  have h3 : 4 * g + 2 - 1 = 4 * g + 1 := by omega
  rw [h3]
  zify [h2]
  nlinarith

private theorem w835464 (hu : IsUnit (small g : R)) : IsUnit (((4 * g + 2 : ℕ)) : R) := by
  have hd : 4 * g + 2 ∣ small g := Nat.dvd_factorial (by omega) (Nat.le_self_pow (by norm_num) _)
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) hu

theorem w551201 {C : w569116 R g} (hC : C.v225906) {a : ℕ} (ha : 2 * g ≤ a) (b : Fin a → R) : w371391 a (C.v688623 b) := by
  unfold w569116.v688623
  refine w143001 (w882896.w887295 hC ha) fun n hn => ?_
  rw [HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun h _ => by rw [HahnSeries.coeff_smul, w672114 hC ha h.2 n hn, smul_zero]

theorem w208957 (w433768 : w411010) {C : w569116 R g} (hC : C.v225906) (hg : 0 < g) {t : R}
    (ht : ((2 * g : ℕ) : R) * t = 1) (F₁ : MvPolynomial (Fin 2) R)
    (hF₁ : w331596 (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) F₁) :
    w371391 (4 * g ^ 2 - 1) (t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁)) := by
  obtain ⟨-, w264725⟩ := w433768 R (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) (by omega) (by omega)
    (w359432 g) (w882896.w887295 hC le_rfl) (w882896.w887295 hC (by omega))
  have := (w264725 F₁ hF₁).2.1 t ht
  rwa [w143422 hg] at this

theorem w575361 (w433768 : w411010) {C : w569116 R g} (hC : C.v225906) (hg : 0 < g)
    (hu : IsUnit (small g : R)) (b : Fin (4 * g + 2) → ℕ) (b' : Fin (4 * g + 3) → ℕ) (F₂ : MvPolynomial (Fin 2) R)
    (hF₂ : w331596 (4 * g + 2) (4 * g + 3) (C.v688623 fun h => (b h : R)) (C.v688623 fun h => (b' h : R)) F₂)
    {y : R⸨X⸩} (hy : w371391 (4 * g ^ 2 - 1) y) :
    w371391 (13 * (4 * g ^ 2 - 1) + 1) (aeval ![C.v688623 fun h => (b h : R), C.v688623 fun h => (b' h : R)] (pderiv 1 F₂) +
      y * C.f (12 * (4 * g ^ 2 - 1) + 1)) := by
  obtain ⟨-, w264725⟩ := w433768 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (w675345 g)
    (w551201 hC (by omega) fun h => (b h : R)) (w551201 hC (by omega) fun h => (b' h : R))
  have h4 := w835464 hu
  have hm := (w264725 F₂ hF₂).2.1 (↑h4.unit⁻¹ : R) h4.mul_val_inv
  set A := aeval ![C.v688623 fun h => (b h : R), C.v688623 fun h => (b' h : R)] (pderiv 1 F₂)
  have hlt := w648407 hg
  have hA : ∀ n ≤ -((13 * (4 * g ^ 2 - 1) + 1 : ℕ) : ℤ), A.coeff n = 0 := by
    intro n hn
    have hA' : A = ((4 * g + 2 : ℕ) : R) • ((↑h4.unit⁻¹ : R) • A) := by rw [smul_smul, h4.mul_val_inv, one_smul]
    have hc : (((4 * g + 2 - 1) * (4 * g + 3) : ℕ) : ℤ) < ((13 * (4 * g ^ 2 - 1) + 1 : ℕ) : ℤ) := by exact_mod_cast hlt
    rw [hA', HahnSeries.coeff_smul, hm.2 n (by omega), smul_zero]
  have hM : 2 * g ≤ 12 * (4 * g ^ 2 - 1) + 1 := by
    have : 4 ≤ 4 * g ^ 2 := by nlinarith
    have : g ≤ g ^ 2 := by nlinarith
    omega
  have w728137 := w882896.w558704 hy (w882896.w887295 hC hM)
  rw [show 4 * g ^ 2 - 1 + (12 * (4 * g ^ 2 - 1) + 1) = 13 * (4 * g ^ 2 - 1) + 1 by ring] at w728137
  rw [add_comm A]
  exact w143001 w728137 hA

theorem w760857 (w433768 : w411010) {C : w569116 R g} (hC : C.v225906) (hg : 0 < g) (hu : IsUnit (small g : R))
    {t : R} (ht : ((2 * g : ℕ) : R) * t = 1) (b : Fin (4 * g + 2) → ℕ) (b' : Fin (4 * g + 3) → ℕ) :
    ∃ d, C.w764988 t b b' d := by
  obtain ⟨⟨F₁, hF₁, -⟩, -⟩ := w433768 R (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) (by omega) (by omega)
    (w359432 g) (w882896.w887295 hC le_rfl) (w882896.w887295 hC (by omega))
  have hy := w208957 w433768 hC hg ht F₁ hF₁
  obtain ⟨⟨F₂, hF₂, -⟩, -⟩ := w433768 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (w675345 g)
    (w551201 hC (by omega) fun h => (b h : R)) (w551201 hC (by omega) fun h => (b' h : R))
  have hw := w575361 w433768 hC hg hu b b' F₂ hF₂ hy
  obtain ⟨⟨F₃, w176862, -⟩, -⟩ := w433768 R _ _ _ _ (w228077 hg) (by omega) (w890336 _) hy hw
  exact ⟨F₃.coeff 0, F₁, F₂, F₃, _, hF₁, hF₂, rfl, w176862, rfl⟩

theorem w332910 (w433768 : w411010) {C : w569116 R g} (hC : C.v225906) (hg : 0 < g) (hu : IsUnit (small g : R))
    {t : R} (ht : ((2 * g : ℕ) : R) * t = 1) {b : Fin (4 * g + 2) → ℕ} {b' : Fin (4 * g + 3) → ℕ} {d d' : R}
    (hd : C.w764988 t b b' d) (hd' : C.w764988 t b b' d') : d = d' := by
  obtain ⟨F₁, F₂, F₃, y, h₁, h₂, rfl, h₃, rfl⟩ := hd
  obtain ⟨F₁', F₂', F₃', y', h₁', h₂', rfl, h₃', rfl⟩ := hd'
  obtain ⟨w075822, -⟩ := w433768 R (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) (by omega) (by omega)
    (w359432 g) (w882896.w887295 hC le_rfl) (w882896.w887295 hC (by omega))
  obtain rfl := w075822.unique h₁' h₁
  obtain ⟨w865683, -⟩ := w433768 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (w675345 g)
    (w551201 hC (by omega) fun h => (b h : R)) (w551201 hC (by omega) fun h => (b' h : R))
  obtain rfl := w865683.unique h₂' h₂
  have hy := w208957 w433768 hC hg ht F₁' h₁
  obtain ⟨w699285, -⟩ := w433768 R _ _ _ _ (w228077 hg) (by omega) (w890336 _) hy
    (w575361 w433768 hC hg hu b b' F₂' h₂ hy)
  rw [w699285.unique h₃ h₃']

theorem w219773 (w433768 : w411010) {C : w569116 R g} (hC : C.v225906) (hg : 0 < g) (hu : IsUnit (small g : R))
    {t : R} (ht : ((2 * g : ℕ) : R) * t = 1) {b : Fin (4 * g + 2) → ℕ} {b' : Fin (4 * g + 3) → ℕ} {d : R}
    (hd : C.w764988 t b b' d) {R' : Type} [CommRing R'] (ρ : R →+* R') : (C.map ρ).w764988 (ρ t) b b' (ρ d) := by
  obtain ⟨F₁, F₂, F₃, y, h₁, h₂, rfl, h₃, rfl⟩ := hd
  have hm₁ := w882896.w887295 hC (j := 2 * g) le_rfl
  have hm₂ := w882896.w887295 hC (j := 2 * g + 1) (by omega)
  have hb := w551201 hC (show 2 * g ≤ 4 * g + 2 by omega) fun h => (b h : R)
  have hb' := w551201 hC (show 2 * g ≤ 4 * g + 3 by omega) fun h => (b' h : R)
  obtain ⟨-, w312399⟩ := w433768 R (2 * g) (2 * g + 1) _ _ (by omega) (by omega) (w359432 g) hm₁ hm₂
  obtain ⟨-, w610464⟩ := w433768 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (w675345 g) hb hb'
  have hy := w208957 w433768 hC hg ht F₁ h₁
  have hw := w575361 w433768 hC hg hu b b' F₂ h₂ hy
  obtain ⟨-, w897204⟩ := w433768 R _ _ _ _ (w228077 hg) (by omega) (w890336 _) hy hw
  have w044520 : ∀ {a : ℕ} (c : Fin a → ℕ), (C.map ρ).v688623 (fun h => (c h : R')) = (C.v688623 fun h => (c h : R)).map ρ := by
    intro a c
    rw [← BaseChange.v907323]
    simp only [w569116.v688623, map_add, map_sum, BaseChange.v907323, BaseChange.v916809, map_natCast]
    rfl
  have hf : ∀ j, (C.map ρ).f j = (C.f j).map ρ := fun _ => rfl
  have w754174 : ρ t • aeval ![(C.map ρ).f (2 * g), (C.map ρ).f (2 * g + 1)] (pderiv 1 (map ρ F₁)) =
      (t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁)).map ρ := by
    rw [BaseChange.v916809, w419262.w731004, pderiv_map]
    rfl
  have w933906 : aeval ![(C.map ρ).v688623 fun h => (b h : R'), (C.map ρ).v688623 fun h => (b' h : R')] (pderiv 1 (map ρ F₂)) +
      ρ t • aeval ![(C.map ρ).f (2 * g), (C.map ρ).f (2 * g + 1)] (pderiv 1 (map ρ F₁)) *
        (C.map ρ).f (12 * (4 * g ^ 2 - 1) + 1) =
      (aeval ![C.v688623 fun h => (b h : R), C.v688623 fun h => (b' h : R)] (pderiv 1 F₂) +
        t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁) * C.f (12 * (4 * g ^ 2 - 1) + 1)).map ρ := by
    rw [w754174, w044520, w044520, hf]
    simp only [← BaseChange.v907323, map_add, map_mul]
    congr 1
    rw [show ∀ (P : MvPolynomial (Fin 2) R) (y z : R⸨X⸩), BaseChange.v938832 ρ (aeval ![y, z] P) =
      aeval ![y.map ρ, z.map ρ] (map ρ P) from fun P y z => w419262.w731004 ρ P y z, pderiv_map]
    rfl
  refine ⟨map ρ F₁, map ρ F₂, map ρ F₃, _, ?_, ?_, rfl, ?_, (coeff_map ρ F₃ 0).symm⟩
  · exact (w312399 F₁ h₁).1 R' ρ _ _ (w890256 ρ hm₁) (w890256 ρ hm₂) fun _ _ => ⟨rfl, rfl⟩
  · rw [w044520, w044520]
    exact (w610464 F₂ h₂).1 R' ρ _ _ (w890256 ρ hb) (w890256 ρ hb') fun _ _ => ⟨rfl, rfl⟩
  · rw [w933906, w754174]
    exact (w897204 F₃ h₃).1 R' ρ _ _ (w890256 ρ hy) (w890256 ρ hw) fun _ _ => ⟨rfl, rfl⟩

end w439130.w705092.w541206.v228379.w938072
