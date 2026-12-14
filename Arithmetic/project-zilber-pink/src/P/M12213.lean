import P.M74285

open scoped NNReal
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w357961.w080701.w181844 w903466

namespace w069902

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {Q : ℕ} [NeZero Q] {Δ Γ Θ : Type}

omit [NeZero p] in
theorem w855978 {D : w131897 → Γ} {T : w131897 → Θ} {V : w131897 → Δ} (h : Indep D T) (hV : w704569 V T) {a : W.M.F}
    (ha : w080701.v050344 T a) (l : ℝ≥0) : l • w851296 W D ⊞₂ (a ⊞₂ l • w851296 W V) = a ⊞₂ l • w851296 W (v908891 D V) := by
  have w354734 := (w386961 (W := W) h.1).smul l
  have w900527 : w080701.v050344 D (l • w851296 W D) := w979112 (w866599 h.1) l
  have w249025 : w080701.v050344 T (l • w851296 W V) := (w979112 (w866599 (h.2.1.w966344 hV)) l).mono hV
  rw [(w878789 (w667195 h hV)).1, w658576, w661912 a, (w408906 h w354734 w900527 w249025 ha).2]
  exact w661912 _ _

omit [NeZero Q] in
theorem w873614 {j : ℕ} {Z : w131897 → Δ} {x : Δ → ZMod Q} {a : W.M.F} {l : ℝ≥0} {Y : w583508 W j}
    (hY : w462865 Z x a l Y) (ha : w080701.v050344 Z a) {D E : w131897 → ZMod (p ^ j)} (hu : w369767 (v908891 D E))
    (hi : Indep (v908891 D E) Z) :
    l • w851296 W D ⊞₂ Y E = w831599 (v908891 D E) (a ⊞₂ l • w851296 W (v908891 D (v156606 (x ∘ Z) (w136914 E)))) := by
  obtain ⟨-, w087680, w019238⟩ := w250976.1 hu
  have w951392 : Indep D (v908891 Z E) := w667195 (w426155 w019238 hi) (w810160 (w240671 _ _) (w918754 _ _))
  have w249025 : w704569 (v156606 (x ∘ Z) (w136914 E)) (v908891 Z E) := by w539688
  have w338389 : w080701.v050344 (v908891 Z E) (a ⊞₂ l • w851296 W (v156606 (x ∘ Z) (w136914 E))) :=
    w005887 (ha.mono (w918754 _ _)) (w979112 (w866599 ((w951392.2.1).w966344 w249025)) l |>.mono w249025)
  rw [hY.2 E w087680 (w838602 hi (w240671 _ _)), w936722, w542026 (by w539688) (w894535 E),
    ← w680648 w951392 (w240671 _ _) ((w386961 (W := W) w951392.1).smul l) (w979112 (w866599 w951392.1) l) w338389,
    w855978 w951392 w249025 (ha.mono (w918754 _ _))]

theorem w340956 {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : w626514 p n l θ R t J) (hj : j ≤ n) (hQ : Real.log Q ≤ J) :
    J⁻¹ ^ 3 ≤ 1 / 2 ∧
      4 * l * √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤ 1 := by
  obtain ⟨hn, ht, htJ⟩ := hN.w536605
  have w513829 : 16 ≤ J := by nlinarith
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by exact_mod_cast NeZero.ne Q), Real.log_pow]
    have : (j : ℝ) * Real.log p ≤ n * Real.log p := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) lp
    linarith
  have w416359 : 0 < J⁻¹ ^ 3 := by positivity
  have w565506 : 2 * J⁻¹ ^ 3 ≤ 2⁻¹ := by
    have : J⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) w513829
    have : J⁻¹ ^ 3 ≤ 16⁻¹ ^ 3 := pow_le_pow_left₀ (by positivity) this 3
    norm_num at this ⊢
    linarith
  have mono : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨w416359.le, by linarith⟩ ⟨by linarith, w565506⟩ (by linarith)
  have inner : J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J⁻¹ ^ 3 * J := by
    nlinarith
  have root := Real.sqrt_le_sqrt (add_le_add mono inner)
  have := hN.w176568
  have w702372 : (0 : ℝ) ≤ l := l.2
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left root w702372]⟩

end w069902

open w069902 in
theorem w866538 : w069902 := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN hj hs hY hP
  obtain ⟨E, w087680, w680519⟩ := w264918 (ZMod (p ^ j)) hs.loc
  obtain ⟨D, uD, w951392⟩ := w264918 (ZMod (p ^ j)) (w087680.1.v908891 hs.loc)
  have w019238 : Indep D E := w667195 w951392 (w918754 _ _)
  have w769206 : Indep (v908891 D E) Z := (w257808 w951392 w680519).symm
  set E' : w131897 → ZMod (p ^ j) := fun ω => E ω + D ω with w745764
  have w767909 : w704569 E' (v908891 D E) := by rw [w745764]; w539688
  obtain ⟨w143549, w783980⟩ := shift w087680 w019238.symm (w656511 D)
  have part : w704569 (v908891 D E) (v908891 D E') := fun ω ω' e => by
    simp only [v908891, Prod.mk.injEq, w745764] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  have w400212 : Indep (v908891 D E') Z := w838602 w769206 (w810160 (w918754 _ _) w767909)
  refine w208704 hY.1 (w315389 w401404 l) (w291054 w087680 uD w019238.symm) ?_
  rw [w661912 (Y _), w661912 (Y E), w873614 hY hs.fix (w291054 uD w143549 w783980.symm) w400212,
    w873614 hY hs.fix (w291054 uD w087680 w019238) w769206, w542026 (w810160 (w918754 _ _) w767909) part]
  set S : ZMod (p ^ j) × ZMod (p ^ j) → ℤ := fun c => (c.1.val : ℤ) + c.2.val - ((c.2 + c.1).val : ℤ) with hS
  have size : ∀ ω, |(S (v908891 D E ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (v908891 D E ω) := fun ω => by
    refine ⟨?_, ?_⟩
    · have h₁ := (ZMod.val_lt (D ω)); have h₂ := ZMod.val_lt (E ω); have h₃ := ZMod.val_lt (E ω + D ω)
      have b₁ : ((D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₁.le
      have b₂ : ((E ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₂.le
      have b₃ : ((E ω + D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₃.le
      simp only [hS, v908891]
      push_cast
      rw [abs_le]
      constructor <;> linarith [hs.size.1, (Nat.cast_nonneg (D ω).val : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (E ω).val : (0 : ℝ) ≤ _), (Nat.cast_nonneg (E ω + D ω).val : (0 : ℝ) ≤ _)]
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [hS, v908891]
      push_cast
      simp
      abel
  obtain ⟨g, ⟨w674759, w315688⟩, ga⟩ := hP (v908891 D E) S w769206 size
  have w988487 : w205776 g D = D := w999899 w674759 (w918754 _ _)
  have w495287 : w205776 g E' = E' := w999899 w674759 w767909
  set V := v908891 D (v156606 (x ∘ Z) (w136914 E')) with hV
  have w249025 : w704569 V (v908891 Z (v908891 D E)) := by rw [hV, w745764]; w539688
  have w224538 : Loc V := (hs.loc.v908891 w769206.1).w966344 w249025
  rw [← w348128 (v908891 D E) _ g w674759, w622988, w674759]
  refine (w207485 _ _ _).trans ?_
  have w769639 : w205776 g V = v908891 D (v156606 (w205776 g (x ∘ Z)) (w136914 E')) := by
    show v908891 (w205776 g D) (v156606 (w205776 g (x ∘ Z)) (w136914 (w205776 g E'))) = _
    rw [w988487, w495287]
  rw [w497732, smul_comm, w700113 g w224538, w769639]
  refine (w933315 _ _ _ _).trans ?_
  have iX : Indep (x ∘ Z) (v908891 D E) := w838602 w769206.symm fun ω ω' e => by simp only [Function.comp, e]
  obtain ⟨u₁, i₁⟩ := w447101 (V := w136914 E') hs.w405995 iX (by rw [w745764]; w539688)
  obtain ⟨w188269, i₂⟩ := w447101 (V := w136914 E) hs.w405995 iX (by w539688)
  obtain ⟨u₃, i₃⟩ := w447101 (V := w136914 D) w188269 i₂ (by w539688)
  have w371077 : w369767 V := w291054 uD u₁ (w667195 i₁ (w918754 _ _)).symm
  have w115307 := w371077.w205776 g
  rw [w769639] at w115307
  have w406260 := w291054 uD u₃ (w667195 i₃ (w918754 _ _)).symm
  have w118672 : w851296 W (v908891 D (v156606 (x ∘ Z) (w136914 E))) = w851296 W (v908891 D (v156606 (v156606 (x ∘ Z) (w136914 E)) (w136914 D))) := by
    refine w715882 (fun ω ω' e => ?_) fun ω ω' e => ?_ <;> simp only [v908891, v156606, w136914, Prod.mk.injEq] at e ⊢ <;>
      obtain ⟨e₁, e₂⟩ := e
    · rw [e₁] at e₂
      exact ⟨e₁, add_right_cancel e₂⟩
    · exact ⟨e₁, by rw [e₂, e₁]⟩
  have hpr : v780494 (fun ω => v908891 D (v156606 (w205776 g (x ∘ Z)) (w136914 E')) ω ≠ v908891 D (v156606 (v156606 (x ∘ Z) (w136914 E)) (w136914 D)) ω) ≤
      J⁻¹ ^ 3 := by
    refine (w344807 fun ω w713276 => ?_).trans w315688
    intro heq
    apply w713276
    simp only [v908891, v156606, Prod.mk.injEq, true_and]
    rw [heq]
    simp only [v156606, hS, w136914, w745764, v908891, Function.comp]
    push_cast
    ring
  obtain ⟨w755921, w353121⟩ := w340956 hN hj hs.size.2.2
  have w305471 := w963759 (w315389 (w401404 (W := W)) l) (v171196.1 ((w291415 (W := W)).smul l)) w115307 w406260 hpr w755921
  rw [w118672]
  linarith

end w439130.E.w999802
