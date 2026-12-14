import P.M83913

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.BaseChange
open HahnSeries (single)

variable {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ}

def v938832 (ρ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map ρ
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (ρ : R →ₙ+* R')
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

theorem v907323 (ρ : R →+* R') (y : R⸨X⸩) : v938832 ρ y = y.map ρ := rfl

theorem v916809 (ρ : R →+* R') (a : R) (y : R⸨X⸩) : (a • y).map ρ = ρ a • y.map ρ := by
  ext n; simp

theorem w611220 (ρ : R →+* R') (n : ℤ) (a : R) : (single n a).map ρ = single n (ρ a) := by
  ext m; simp [HahnSeries.coeff_single]; split_ifs <;> simp

theorem w323695 (ρ : R →+* R') (y : R⸨X⸩) :
    (LaurentSeries.derivative R y).map ρ = LaurentSeries.derivative R' (y.map ρ) := by
  ext n; simp

theorem v439727 {R₀ : Type} [CommRing R₀] {ρ : R₀ →+* R} (hρ : Function.Injective ρ) :
    Function.Injective fun y : R₀⸨X⸩ => y.map ρ := by
  intro y z h
  ext n
  exact hρ (by simpa using congrArg (fun w : R⸨X⸩ => w.coeff n) h)

theorem w473326 (y : R⸨X⸩) : {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  have hl' : y.coeff (-(l : ℤ)) ≠ 0 := hl
  simp only [Set.mem_Iic]
  by_contra h
  exact hl' (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

theorem w161942 (ρ : R →+* R') (C : w569116 R g) (i : ℕ) (y : R⸨X⸩) :
    (C.map ρ).v137121 i (y.map ρ) = ρ (C.v137121 i y) := by
  simp only [w569116.v137121, map_sub, HahnSeries.map_coeff, w569116.map]
  rw [map_finsum ρ]
  · simp [map_mul]
  · exact (w473326 y).subset fun l hl => by
      simp only [Function.mem_support] at hl
      exact left_ne_zero_of_mul hl

theorem w314033 (ρ : R →+* R') (C : w569116 R g) : (C.map ρ).v511422 = ρ C.v511422 := by
  rw [w569116.v511422, w569116.v511422, RingHom.map_det]
  congr 1
  ext h h'
  show _ = ρ (C.v137121 C.top _)
  rw [← w161942]
  rw [← v907323, map_mul, map_mul, v907323, v907323, v907323,
    w611220, w323695, ρ.map_one]
  rfl

theorem w563119 (ρ : R →+* R') {s : Set R⸨X⸩} {y : R⸨X⸩} (hy : y ∈ Submodule.span R s) :
    y.map ρ ∈ Submodule.span R' ((fun z : R⸨X⸩ => z.map ρ) '' s) := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [← v907323, map_zero]; exact zero_mem _
  | add x z _ _ hx hz => rw [← v907323, map_add]; exact add_mem hx hz
  | smul a x _ hx => rw [v916809]; exact Submodule.smul_mem _ _ hx

theorem w121456 (ρ : R →+* R') {C : w569116 R g} (hC : C.v225906) : (C.map ρ).v225906 where
  card := hC.card
  range := hC.range
  one := by
    show (C.f 0).map ρ = 1
    rw [hC.one, ← v907323, map_one]
  zero j hj := by
    show (C.f j).map ρ = 0
    rw [hC.zero j hj, ← v907323, map_zero]
  w730648 j hj i hi := by
    show ((C.f j).map ρ).coeff _ = _
    rw [HahnSeries.map_coeff, hC.w730648 j hj i hi]
    split_ifs <;> simp
  mul i j := by
    have h := w563119 ρ (hC.mul i j)
    rw [← Set.range_comp] at h
    show (C.f i).map ρ * (C.f j).map ρ ∈ _
    rw [← v907323, ← v907323, ← map_mul]
    exact h

theorem w358382 (ρ : R →+* R') {C : w569116 R g} (h : C.v645707) : (C.map ρ).v645707 := by
  refine ⟨?_, fun k hk w105152 => ?_⟩
  · show (C.f (2 * g)).map ρ = _
    rw [h.1, w611220, map_one]
  · show ((C.f (C.top + 2 * g - k)).map ρ).coeff _ = 0
    rw [HahnSeries.map_coeff]
    exact (congrArg ρ (h.2 k hk w105152)).trans (map_zero ρ)

theorem w843667 (ρ : R →+* R') {C : w569116 R g} {y : R⸨X⸩} (hy : y ∈ C.ring) :
    y.map ρ ∈ (C.map ρ).ring := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Algebra.subset_adjoin ⟨j, rfl⟩
  | algebraMap r =>
    rw [w752861, w611220, ← w752861]
    exact Subalgebra.algebraMap_mem _ _
  | add x z _ _ hx hz => rw [← v907323, map_add]; exact add_mem hx hz
  | mul x z _ _ hx hz => rw [← v907323, map_mul]; exact mul_mem hx hz

theorem v187437 (ρ : R →+* R') {C C' : w569116 R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    {Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩} (h : C.v463352 C' μ Φ) (w763155 : w575226 (Units.map (ρ : R →* R') μ) Φ')
    (hcomm : ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) :
    (C.map ρ).v463352 (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ' := by
  refine ⟨w763155, le_antisymm ?_ ?_⟩
  · rw [Subalgebra.map_le, w569116.ring, Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    show Φ' ((C.f j).map ρ) ∈ (C'.map ρ).ring
    rw [hcomm]
    apply w843667
    rw [← h.2]
    exact Subalgebra.mem_map.2 ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
  · rw [w569116.ring, Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    have hj : C'.f j ∈ C'.ring := Algebra.subset_adjoin ⟨j, rfl⟩
    rw [← h.2] at hj
    obtain ⟨y, hy, w931535⟩ := Subalgebra.mem_map.1 hj
    refine Subalgebra.mem_map.2 ⟨y.map ρ, w843667 ρ hy, ?_⟩
    show Φ' (y.map ρ) = (C'.f j).map ρ
    rw [hcomm]
    exact congrArg (fun w : R⸨X⸩ => w.map ρ) w931535

open Classical in
def v576004 {R₀ : Type} [CommRing R₀] (ρ : R₀ →+* R) (y : R⸨X⸩) : R₀⸨X⸩ where
  coeff n := if y.coeff n = 0 then 0 else Function.invFun ρ (y.coeff n)
  isPWO_support' := y.isPWO_support.mono fun n hn => by
    by_contra h
    have h0 : y.coeff n = 0 := by simpa using h
    exact hn (by simp [h0])

open Classical in
theorem w613255 {R₀ : Type} [CommRing R₀] (ρ : R₀ →+* R) {y : R⸨X⸩} (hy : ∀ n, y.coeff n ∈ ρ.range) :
    (v576004 ρ y).map ρ = y := by
  ext n
  show ρ (if y.coeff n = 0 then 0 else Function.invFun ρ (y.coeff n)) = y.coeff n
  split_ifs with h
  · rw [map_zero, h]
  · exact Function.invFun_eq (hy n)

theorem w639308 {R₀ : Type} [CommRing R₀] (ρ : R₀ →+* R) (hρ : Function.Injective ρ)
    {C : w569116 R g} (hC : C.v225906) (w554030 : ∀ y, y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l)
    (hc : ∀ j w, C.c j w ∈ ρ.range) :
    ∃ C₀ : w569116 R₀ g, C₀.v225906 ∧ C₀.map ρ = C ∧ (C.v645707 → C₀.v645707) ∧ (C.v307400 → C₀.v307400) := by
  have hrange : ∀ j n, (C.f j).coeff n ∈ ρ.range := fun j n => by
    simpa [w569116.c] using hc j (n + j)
  let C₀ : w569116 R₀ g := ⟨C.w658876, fun j => v576004 ρ (C.f j)⟩
  have hf : ∀ j, (C₀.f j).map ρ = C.f j := fun j => w613255 ρ (hrange j)
  have hinj := v439727 hρ
  have hcoeff : ∀ j n, ρ ((C₀.f j).coeff n) = (C.f j).coeff n := fun j n => by
    rw [← HahnSeries.map_coeff, hf]
  have w428092 : C₀.map ρ = C := by
    show w569116.mk C.w658876 (fun j => (v576004 ρ (C.f j)).map ρ) = C
    simp only [w613255 ρ (hrange _)]
  refine ⟨C₀, ⟨hC.card, hC.range, ?_, fun j hj => ?_, fun j hj i hi => ?_, fun i j => ?_⟩, w428092, fun hN => ?_,
    fun hE j w hw => ?_⟩
  · apply hinj
    simp only [hf, hC.one]
    rw [← v907323, map_one]
  · apply hinj
    simp only [hf, hC.zero j hj]
    rw [← v907323, map_zero]
  · apply hρ
    rw [hcoeff, hC.w730648 j hj i hi]
    split_ifs <;> simp
  · set P₀ := C₀.f i * C₀.f j
    have hP : P₀.map ρ = C.f i * C.f j := by
      rw [← v907323, map_mul, v907323, v907323, hf, hf]
    have hmem : C.f i * C.f j ∈ C.ring :=
      mul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) (Algebra.subset_adjoin ⟨j, rfl⟩)
    have hfin : (Function.support fun l : ℕ => P₀.coeff (-(l : ℤ)) • C₀.f l).Finite :=
      (w473326 P₀).subset fun l hl => by
        simp only [Function.mem_support] at hl
        exact fun h0 => hl (by rw [h0, zero_smul])
    have w986894 : P₀ = ∑ᶠ l : ℕ, P₀.coeff (-(l : ℤ)) • C₀.f l := by
      apply hinj
      show P₀.map ρ = (∑ᶠ l : ℕ, P₀.coeff (-(l : ℤ)) • C₀.f l).map ρ
      rw [← v907323, ← v907323, map_finsum (v938832 ρ) hfin]
      simp only [v907323, v916809, hf]
      rw [hP, (w554030 _).1 hmem]
      congr 1
      ext1 l
      rw [← HahnSeries.map_coeff, hP]
    rw [w986894, finsum_eq_sum _ hfin]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · refine ⟨hinj ?_, fun k hk w105152 => hρ ?_⟩
    · show (C₀.f (2 * g)).map ρ = (single (-(2 * g : ℕ) : ℤ) (1 : R₀)).map ρ
      rw [hf, hN.1, w611220, ρ.map_one]
    · show ρ ((C₀.f (C.top + 2 * g - k)).coeff (-(C.top : ℤ))) = ρ 0
      rw [hcoeff, map_zero]
      exact hN.2 k hk w105152
  · apply hρ
    show ρ ((C₀.f j).coeff (w - j)) = ρ 0
    rw [hcoeff, map_zero]
    exact hE j w hw

end w439130.w705092.w541206.BaseChange
