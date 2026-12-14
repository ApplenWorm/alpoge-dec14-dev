import P.M57609
import P.M16955
import P.M04207
import P.M06831
import P.M43550
import P.M69934
import P.M77897

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w873140
open w357961 w357961.w322504 w357961.v747052 w357961.w903466 w357961.w080701 w357961.w560388
open w357961.w560388.w779380
open w357961.w560388.w779380.w049257

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ} {ζ : w075803.w745122 W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → w131897 → ZMod (p ^ n)}

section w400208
variable (d : w704127 ζ κ j E)

private theorem w087527 (β : σ) {i : ℕ} (hi : i ≤ j β + 1) :
    w169362 (d.b.w553964 β) ((d.b.X β).ζ (v642264 (v663444 0) i)) = ζ E (w174216 n (β, false) i) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rcases i with _ | i
  · rw [w232462, (d.b.X β).w727006.bot, w119480, w483902 h d.w405995, w169362, w322504.w608777]
  · have lt : i < n := (Nat.le_of_succ_le_succ hi).trans_lt (d.lt β)
    simpa [w604890 h d.w405995 _ ⟨i, lt⟩, v040221] using
      d.b.w166783 β 0 ⟨i, lt⟩ (Nat.le_of_succ_le_succ hi)

private theorem w650873 (β : σ) {i : ℕ} (hi : i ≤ j β) :
    w169362 (d.b.w553964 β) ((d.b.X β).ζ (v642264 (v663444 1) (i + 1))) = ζ E (w174216 n (β, true) (i + 1)) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  exact (d.b.w919275 β ⟨i, hi.trans_lt (d.lt β)⟩ hi).trans
    (w604890 h d.w405995 (β, true) ⟨i, _⟩).symm

private theorem w893622 (β : σ) (z : ZMod (p ^ (j β + 1))) :
    (d.v663616 β z).up = w169362 (d.b.w553964 β) ((d.b.X β).ζ (v642264 (v663444 0 + z • v663444 1) (j β + 1))) :=
  congrArg (w169362 (d.b.w553964 β)) ((d.b.X β).w744189 z)

private theorem w316009 (β : σ) :
    (d.v663616 β 0).up = w169362 (d.b.w553964 β) ((d.b.X β).ζ (v642264 (v663444 0) (j β + 1))) := by
  rw [w893622, _root_.zero_smul, add_zero]

private def w145913 : σ × Bool → w357961.w560388.w816164 W.M
  | (β, false) => d.v663616 β 0
  | (β, true) => d.v598741 β

private theorem w895350 : ∀ q, (w145913 d q).up = ζ E (w174216 n q (j q.1 + 1))
  | (β, false) => (w316009 d β).trans (w087527 d β le_rfl)
  | (β, true) => w650873 d β le_rfl

private def w821863 : w420018 (σ × Bool → ℝ) (W.M.Sub Unit) :=
  d.C.v663963 (flat σ) (flat σ).measurable

private theorem w011955 : ∃ f : σ × Bool → Lp ℝ 2 (w821863 d).ν,
    (∀ q, f q =ᵐ[(w821863 d).ν] fun x => x q) ∧
      ∀ q, (w821863 d).w499190 (f q) = ζ E (w174216 n q (j q.1 + 1)) := by
  have cells : ∀ q a, (w821863 d).cell {x | a ≤ x q} = (w145913 d q).up.step a ∧
      (w821863 d).cell {x | a ≤ -x q} = (w145913 d q).w807418.step a := by
    rintro ⟨β, _ | _⟩ a
    · exact ⟨d.w697426.w562258 β a, d.w697426.w131698 β a⟩
    · exact ⟨d.w697426.w361322 β a, d.w697426.w740434 β a⟩
  choose f hf w499190 _ using w560912.w638511 (w821863 d) cells
  exact ⟨f, hf, fun q => (w499190 q).trans (w895350 d q)⟩

include d in
private theorem w151097 (w : (σ × Bool) × Fin n → ℝ≥0) (a : σ × Bool → ℝ≥0) (b : ℝ≥0) :
    v645707 (b • ζ E w ⊞₂ w381257 Finset.univ fun q => a q • ζ E (w174216 n q (j q.1 + 1))) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  simp only [← h.smul E _ _ d.w405995, ← w338109 h d.w405995, ← h.add E _ _ d.w405995]
  exact d.ex.normal E _ d.w405995

include d in
private theorem w860880 (q q' : σ × Bool) :
    w530770 (ζ E (w174216 n q (j q.1 + 1))) (ζ E (w174216 n q' (j q'.1 + 1))) =
      if q = q' then (j q.1 + 1) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [w460754 h d.w405995 _ _ (d.lt _) (d.lt _)]
  split_ifs with e
  · simp [e]
  · rfl

private def w181059 (n : ℕ) (j : σ → ℕ) (β : σ) : (σ × Bool) × Fin n → ℝ≥0 :=
  w174216 n (β, false) (j β) + w174216 n (β, true) 1 + w174216 n (β, false) (j β + 1)

private theorem w348238 (β : σ) : d.v402590 β ⊞₂ (d.v663616 β 0).up = ζ E (w181059 n j β) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [w704127.v402590, w169362, w322504.w127528, w181059, h.add E _ _ d.w405995, h.add E _ _ d.w405995,
    ← w087527 d β (j β).le_succ, ← w650873 d β (Nat.zero_le _),
    ← w087527 d β le_rfl, w316009]

private theorem w867545 (β : σ) (a : ℝ) :
    (w821863 d).w911999 ((ζ E (w181059 n j β)).step a) := fun F hF => by
  obtain ⟨f, -, w499190⟩ := w011955 d
  rw [← w348238 d, show (d.v663616 β 0).up = _ from w895350 d (β, false), ← w499190]
  exact ((w821863 d).w160584 (fun b G hG => d.w572741 β b _ ((flat σ).measurable hG)) _
    0).2 a F hF

private def w748880 (j : σ → ℕ) (β : σ) : σ × Bool → ℝ :=
  Pi.single (β, false) ((2 * j β + 1) / (j β + 1) : ℝ) + Pi.single (β, true) (1 / (j β + 1) : ℝ)

private theorem w548846 (β : σ) (x : σ × Bool → ℝ) :
    ∑ q, w748880 j β q * x q = x (β, false) + (j β * x (β, false) + x (β, true)) / (j β + 1) := by
  simp only [w748880, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  ring

include d in
private theorem w495603 (β : σ) (q : σ × Bool) {i : ℕ} (hi : i ≤ n) :
    w530770 (ζ E (w174216 n q i)) (ζ E (w181059 n j β)) =
      (if q = (β, false) then (min i (j β) : ℕ) * κ else 0) +
        (if q = (β, true) then (min i 1 : ℕ) * κ else 0) +
        if q = (β, false) then (min i (j β + 1) : ℕ) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [w181059, w011158 h d.w405995, w011158 h d.w405995, w460754 h d.w405995 _ _ hi (d.lt β).le,
    w460754 h d.w405995 _ _ hi ((Nat.zero_le _).trans_lt (d.lt β)), w460754 h d.w405995 _ _ hi (d.lt β)]

include d in
private theorem w702596 (β : σ) (q : σ × Bool) :
    w530770 (ζ E (w174216 n q (j q.1 + 1))) (ζ E (w181059 n j β)) =
      w748880 j β q * ((j q.1 + 1) * κ) := by
  rw [w495603 d β q (d.lt _), w748880, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  by_cases h₁ : q = (β, false)
  · simp [h₁]
    field_simp
    ring
  · by_cases h₂ : q = (β, true)
    · simp [h₂]
      field_simp
    · simp [h₁, h₂]

include d in
private theorem w143153 (β : σ) : w225675 (ζ E (w181059 n j β)) ^ 2 = (4 * j β + 2) * κ := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [← w206583]
  nth_rw 2 [w181059]
  rw [w011158 h d.w405995, w011158 h d.w405995]
  simp only [w044525 (ζ E (w181059 n j β))]
  rw [w495603 d β _ (d.lt β).le, w495603 d β _ ((Nat.zero_le _).trans_lt (d.lt β)),
    w495603 d β _ (d.lt β)]
  simp
  ring

private theorem w523688 (β : σ) :
    ∑ q, w748880 j β q ^ 2 * ((j q.1 + 1) * κ) =
      (4 * j β + 2) * κ - 2 * κ * (j β / (j β + 1)) := by
  simp only [pow_two, mul_assoc, w548846]
  simp [w748880]
  field_simp
  ring

private theorem w430833 (β : σ) (c : ℝ) :
    d.C.w911999 ((d.v402590 β ⊞₂ (d.v663616 β 0).up).step c) := fun F hF => by
  have h := w867545 d β c ((flat σ).symm ⁻¹' F) ((flat σ).symm.measurable hF)
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' F) = F := by ext; simp
  change _ = _ ⊓ d.C.cell (flat σ ⁻¹' _) ⊔ _ ⊓ d.C.cell (flat σ ⁻¹' _ᶜ) at h
  rwa [Set.preimage_compl, back, ← w348238 d] at h

private theorem w570769 (β : σ) (c c' : ℝ) :
    d.C.cell {ω | c ≤ (ω β).1} ⊓ (w616670 ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c' ≤
      (d.v402590 β ⊞₂ (d.v663616 β 0).up).step (c + c') := by
  rw [d.w622778, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast, d.w697426.w562258, ← d.w222759]
  exact w560912.w570824 _ _ c c'

private theorem w788938 (β : σ) (A : Set (v080436 σ)) (c s : ℝ) (hA : MeasurableSet A) (hs : 0 ≤ s)
    (h : ∀ ω ∈ A, (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ c) :
    w553964 (d.C.cell A ⊓ (d.v402590 β ⊞₂ (d.v663616 β 0).up).step c) ≤
      Real.exp (-s ^ 2 / (4 * κ)) * d.C.ν.real A := by
  obtain ⟨f, hf, w499190⟩ := w011955 d
  obtain ⟨μ, _, fst, w263609, law⟩ :=
    w686169 (w821863 d) hf w499190 (w867545 d β) (w151097 d _)
  have pos := d.ex.pos
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' A) = A := by ext; simp
  have hA' := (flat σ).symm.measurable hA
  have w348245 : 0 ≤ (j β : ℝ) / (j β + 1) ∧ (j β : ℝ) / (j β + 1) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have tail := w962781 μ (v := fun q => (j q.1 + 1) * κ) (r := w748880 j β)
    (N := (4 * j β + 2) * κ) (w := 2 * κ) (fun q => by positivity)
    (by rw [w523688]; nlinarith [w348245.1]) (by positivity)
    (by rw [w523688]; nlinarith [w348245.2])
    (fun c b => by simpa only [w860880 d, w702596 d, w143153 d, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← pow_two] using law c b)
    hA' hs (a := c) fun x hx => by rw [w548846]; exact h _ hx
  rw [w263609 _ _ hA', fst, show (w821863 d).ν = d.C.ν.map (flat σ) from rfl,
    map_measureReal_apply (flat σ).measurable hA',
    show (w821863 d).cell _ = d.C.cell (flat σ ⁻¹' _) from rfl,
    back, show 2 * (2 * κ) = 4 * κ by ring] at tail
  rw [w348238 d]
  exact tail

end w400208

theorem w514697 : w098100 := fun _ _ _ _ _ _ _ _ _ _ _ _ d =>
  ⟨{ d.w281695 with
    Ξ := fun β c => (d.v402590 β ⊞₂ (d.v663616 β 0).up).step c
    w990904 := w430833 d
    inf_le := w570769 d
    tail := fun β A c s hA hs h => w788938 d β A c s hA hs h }, rfl⟩

end w439130.w873140
