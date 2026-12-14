import P.M84505

noncomputable section
namespace w439130.v240138.w692647
open w563048.V WithZero w285463 w285463.v861911 w285463.v296206 w478512
open scoped Classical

namespace w702586
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem v863220 (U : ValuationSubring L) {γ : L} (h : γ ≠ 0) (κ : L) : κ / γ ∈ U ↔ U.valuation κ ≤ U.valuation γ := by
  rw [← U.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h))]

theorem v791119 (U : ValuationSubring L) {η κ γ : L} (n : ℕ) (h : κ ≠ 0) (a : η / κ ^ n ∈ U) (b : κ / γ ∈ U) :
    η / γ ^ n ∈ U := by
  have : η / γ ^ n = η / κ ^ n * (κ / γ) ^ n := by
    rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero _ h)]
  exact this ▸ mul_mem a (pow_mem b n)

theorem w812259 [IsAlgClosed K] [w523590 K L] {Φ : w903946} {d : Derivation K L L} {S : v886155 Φ d} {m : ℕ}
    {y : Fin m → v921748 K L} (hy : Function.Injective y) (low : w135607 S y) (d0 : d ≠ 0) {C : w385141 K L} (hC : w714403 d C)
    {n : ℕ} {η : L} (hη : η ∈ w169090 (n • (C + ∑ j, v749107 (y j)))) (P : v921748 K L) :
    ∃ κ ≠ 0, v354363 S {z | P.1 z ≤ 1} κ ∧ P.1 (η / κ ^ n) ≤ 1 := by
  obtain ⟨u1, w780697, u0⟩ := P.w622521
  have du := (w985506 d0 P w780697).1
  have e : P.1 (d P.u) = exp (C P) := by rw [hC P, P.w719894 du]
  have key : ∀ κ ≠ 0, P.1 κ = exp ((C + ∑ j, v749107 (y j)) P) → P.1 (η / κ ^ n) ≤ 1 := fun κ w450000 hk => by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 w450000)) _), hk, ← exp_nsmul]
    exact w459524.1 hη P
  by_cases hP : P ∈ Set.range y
  · obtain ⟨j, rfl⟩ := hP
    refine ⟨_, div_ne_zero du u0, low.2 j _, key _ (div_ne_zero du u0) ?_⟩
    rw [map_div₀, e, u1, ← exp_sub, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finset.sum_eq_single j (fun i _ ne => Finsupp.single_eq_of_ne (hy.ne ne).symm) (by simp)]
    simp
  · refine ⟨_, du, low.1 P _ (by rw [u1, ← exp_zero, exp_le_exp]; omega), key _ du ?_⟩
    rw [e, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne fun c => hP ⟨i, c.symm⟩, add_zero]

end w702586
open w702586

theorem w256891 (h : w185475) : w692647.w576900 := by
  intro K L _ _ _ _ _ _ W hW Φ d S m x y ap hg low
  obtain ⟨w085426, hs⟩ := (h.basic K L W hW).2.2.2.2 x
  have rat : ∀ V : ValuationSubring L, (∀ a ∈ W, algebraMap K L a ∈ V) → v542217 V := fun V hV q => by
    rw [← map_ratCast (algebraMap K L)]
    exact hV _ (hW q)
  have hU : v542217 (w404988 W x) := rat _ fun a => (w085426 a).2
  obtain ⟨s, γ, sU, ⟨x₀, m₀, d₀⟩, lw⟩ := h.w267447 K L Φ d S _ hU
  have d0 : d ≠ 0 := fun e => d₀ (by simp [e])
  obtain ⟨C, hC⟩ := w636393 d0
  obtain ⟨Δ, good, wi, η, hη, one, all⟩ := h.w333572 K L W hW m x y d C ap hg d0 hC
  refine ⟨Δ, good, wi, ?_⟩
  have w331914 : γ ≠ 0 := (lw _ hU sU).1.1
  have w410163 : {z | x.1 z ≤ 1 ∧ x.ev z ∈ (W : Set K)} = (w404988 W x : Set L) := Set.ext fun z => (hs z).2.1.symm
  have main : η / γ ^ 16 ∈ w404988 W x := by
    refine h.w505963 K L W hW _ s _ w085426 sU ⟨x₀, m₀, w148549.2 ?_⟩ (fun O o w232236 => ?_) fun V sV t mt mv => ?_
    · rintro ⟨c, rfl⟩
      exact d₀ (d.map_algebraMap c)
    · by_cases top : O = ⊤
      · exact top ▸ ValuationSubring.mem_top _
      obtain ⟨P, hP⟩ := w336342 O top o
      obtain ⟨κ, w450000, un, le⟩ := w812259 ap.2 low d0 hC hη P
      have w228463 : {z | P.1 z ≤ 1} = (O : Set L) := Set.ext fun z => (hP z).symm
      exact v791119 O 16 w450000 ((hP _).2 le) ((v863220 O w331914 κ).2
        ((h.w319933 K L Φ d S O γ κ (lw O (rat O fun a _ => o a) w232236).1).1 (w228463 ▸ un)))
    · exact v791119 V.V 16 (h.derive K L W hW d d0 V t mv).1 (all V t mv)
        ((v863220 _ w331914 _).2 ((lw _ (rat _ fun a => (V.above a).2) sV).2 t mt))
  rw [w077896, w410163, h.w319933 K L Φ d S _ γ _ (lw _ hU sU).1,
    ← pow_le_pow_iff_left₀ zero_le zero_le (by omega : 16 ≠ 0), ← map_pow, ← map_pow _ γ]
  rw [map_div₀] at one
  rw [← eq_of_div_eq_one one]
  exact (v863220 _ (pow_ne_zero _ w331914) _).1 main

end w439130.v240138.w692647
