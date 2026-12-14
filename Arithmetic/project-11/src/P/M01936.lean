import P.M78262
import P.M01722

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w357961.w080701.v887503 w903466
open w439130.w181769 (v080436 v594492)

namespace w950349

theorem w371930 {p : ℕ} [Fact p.Prime] [NeZero p] {s : Sc} {n j : ℕ} (hj : j ≤ n) {E : w131897 → ZMod (p ^ n)}
    {V : w131897 → ℤ} (h : w648824 s E V) :
    w369767 (v040221 p j ∘ E) ∧ v780494 (fun ω => (v040221 p j ∘ E) ω ≠ w398963 (p ^ j) V ω) ≤ s.J⁻¹ ^ 4 := by
  refine ⟨h.1.comp (w884073 hj), (v724198.w344807 fun ω w713276 heq => w713276 ?_).trans h.2⟩
  simp only [Function.comp_apply, v040221, w398963] at heq ⊢
  rw [heq, ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow p hj)]

end w950349

theorem w674548 (w352537 : w826989) (w549977 : w794693)
    (w400991 : w544833) (w523798 : w135819) : w950349 := by
  intro K A d C n a s _ _ _ 𝒮 Δ k j Q _ Z x v R B ς e δ b Y hA hs w578897 _ hj hQ w573381 hR hB hsrc hY hper
  have ok := hs.ok
  have hL : w439130.w181769.w885911 s := w439130.w181769.w412563.1 w439130.w181769.w803629 s ok
  obtain ⟨C₁, rfl, w046396⟩ := w439130.w181769.w118736 (C₀ := 10) hA le_rfl 2 (w439130.w181769.v836415 (by intro _ _; omega))
  obtain ⟨C₂, rfl, w424751⟩ := w439130.w181769.w625418 (n := n) (C₀ := 10) hA le_rfl 3
    (w439130.w181769.v836415 (by intro _ _; omega))
  have hcop := w439130.w181769.w412563.1
    (w439130.w181769.w073250 (n := n) (C₀ := 10) hA le_rfl 3 (w439130.w181769.v836415 (by intro _ _; omega))) s ok
  rw [w439130.w181769.w412563] at w046396 w424751
  have w075391 : ∀ p, Eqv ((Y p).up n) := fun p g E hE => (hY p).1 g _ (hE.comp (w884073 hj))
  have hJ2 : s.J ≤ s.J ^ 2 := le_self_pow₀ (hL.v207317.trans hL.J) two_ne_zero
  have w308795 : s.lam ^ 138 ≤ s.J := (hL.v049081 (by have := K.w093699; omega)).trans ok.2.2.1
  have h3 : R + s.lam * v594492 s ^ 2 + 2 ≤ s.lam ^ 3 := by
    linarith [hL.w941266, hL.w165315 (show 2 < 3 by omega), hL.v523752 2]
  have hti : s.w109547 3 ≤ s.w109547 1 := hL.w685472 (by omega)
  have w537465 := hL.w827727 3
  have key : ∀ V, w323743 s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.v115716 n 10 k) →
      ∃ u, IsRat d u (R + s.lam * v594492 s ^ 2 + 2) (B + s.lam ^ 138) ∧
        w439130.w181769.w076961 𝒮 (ς + 2 * s.w109547 1) (e + δ + 4) u (fun p => (Y p).up n) V := by
    intro V w604799 hV
    rcases isEmpty_or_nonempty (w353565 10 s.J) with hP | ⟨⟨p₀⟩⟩
    · exact ⟨v, w573381.mono (by nlinarith [mul_nonneg hL.w885716.le (sq_nonneg (v594492 s))]) (by linarith [hL.v523752 138]),
        w953472.mono hper (by linarith [hL.w606793 1]) fun p => isEmptyElim p⟩
    have w512847 := (hsrc p₀).loc
    obtain ⟨g, -, hind⟩ := w400991 (T := fun _ : w131897 => ()) (v724198.w873154 w512847).symm w604799.1
    set V' := w205776 g V
    have w058197 : Indep V' Z := v724198.w838602 hind fun _ _ e => congrArg Prod.fst e
    have w859941 : Loc V' := w604799.1.w205776 g
    have hW : w369767 (v156606 (x ∘ Z) V') := w515275 (hsrc p₀).w405995 (v724198.w838602 w058197.symm fun _ _ e => congrArg x e)
    have w740289 : w439130.w181769.v721114 s Q := by
      have w347544 := (w549977 hs).2.2.2.2.2.2.2
      have w307765 : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
      have w463900 : Real.log Q ≤ Real.log (size n s 0) := Real.log_le_log w307765 (by exact_mod_cast hQ)
      have w308160 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast hs.order
      unfold w439130.w181769.v721114
      nlinarith
    obtain ⟨v₁, hv₁, -, w267359⟩ := w046396 s ok _ v R B hW w740289 w573381 (by linarith [hL.v523752 2]) hB
    rw [show 3 * 2 + 11 = 17 from rfl] at hv₁
    obtain ⟨w, hw, -, w106113⟩ := w424751 s ok 𝒮 V' v₁ _ _ (fun p => b p ⊞₂ s.w900349 • w851296 (𝒮 p).W (v156606 (x ∘ Z) V')) w859941 hv₁
      (by linarith) (by linarith [hL.v049081 (show 17 ≤ 138 by omega)])
    rw [show 30 * 3 + 47 = 137 from rfl] at hw
    have lift : w439130.w181769.w076961 𝒮 (ς + 2 * s.w109547 1) (e + δ + 4) w (fun p => (Y p).up n) V' := by
      refine w953472.mono ((hper.v873474 w267359).v873474 w106113) (by linarith) ?_
      rintro p ⟨⟨⟨hpe, hpd⟩, hp₁⟩, hp₂⟩ E hE
      obtain ⟨w904687, w655835⟩ := w950349.w371930 hj hE
      have w305471 := w523798 ((w352537 hs) p).1 hj (hsrc p) (hY p) hpd V' w058197
        (fun ω => by have := hV (g.1.symm ω); simp only [V', w205776, Function.comp_apply]; linarith) _ w904687 w655835
      have w059894 : (𝒮 p).v133105 (b p ⊞₂ s.w900349 • w851296 (𝒮 p).W (v156606 (x ∘ Z) V')) =
          (𝒮 p).v133105 (b p) ⊞₂ s.w900349 • w851296 (A.res p.1) (v156606 (x ∘ Z) V') := by
        rw [w379801.w046540, w379801.w460046, w379801.w740514 _ hW.1]
      rw [w059894] at hp₂
      have hb := w933315 (A.w420401 p.1 v) (s.w900349 • w851296 (A.res p.1) (v156606 (x ∘ Z) V')) ((𝒮 p).v133105 (b p))
        (s.w900349 • w851296 (A.res p.1) (v156606 (x ∘ Z) V'))
      rw [dist_self] at hb
      rw [← (𝒮 p).w739804] at w305471
      have := dist_triangle (A.w420401 p.1 w) ((𝒮 p).v133105 (w936722 Z x (b p) s.w900349 V')) ((𝒮 p).v133105 ((Y p).up n E))
      have := dist_triangle (A.w420401 p.1 v₁) (A.w420401 p.1 v ⊞₂ s.w900349 • w851296 (A.res p.1) (v156606 (x ∘ Z) V'))
        ((𝒮 p).v133105 (b p) ⊞₂ s.w900349 • w851296 (A.res p.1) (v156606 (x ∘ Z) V'))
      change dist _ ((𝒮 p).v133105 (w936722 Z x (b p) s.w900349 V')) ≤ _ at hp₂
      change dist _ ((𝒮 p).v133105 ((Y p) (v040221 p.1 j ∘ E))) ≤ _ at w305471
      change dist _ ((𝒮 p).v133105 ((Y p) (v040221 p.1 j ∘ E))) ≤ _
      linarith
    refine ⟨g⁻¹ • w, (hw.g hA g⁻¹).mono (by linarith) ?_, ?_⟩
    · linarith [hL.w720961 (show 17 < 138 by omega) (show 137 < 138 by omega)]
    · have back : w205776 g⁻¹ V' = V := funext fun ω => congrArg V (g.1.symm_apply_apply ω)
      simpa only [back] using lift.g w075391 w859941 g⁻¹
  refine ⟨?_, key⟩
  have : NeZero (s.v115716 n 10 k) := ⟨by have := s.w361384 n 10 k; omega⟩
  have w604799 := (w439130.w181769.w412563.1 (w439130.w181769.w023869 (C₀ := 10) n le_rfl)) s ok k 0 w578897
  obtain ⟨u, hu, lift⟩ := key _ w604799 fun ω => by
    have := ZMod.val_lt (v724479 (s.v115716 n 10 k) 0 ω)
    rw [w136914, abs_of_nonneg (by positivity)]
    exact_mod_cast this.le
  choose E₀ w636585 using w439130.w181769.w412563.1 w439130.w181769.w600892 s ok w604799
  have w073250 := hcop 𝒮 u _ _ (fun p => (Y p).up n (E₀ p)) hu h3 (by linarith)
  refine (lift.v873474 w073250).mono (by linarith) fun p hp E hE => ?_
  obtain ⟨w904687, -⟩ := w950349.w371930 hj (w636585 p)
  obtain ⟨g, rfl⟩ := conj' w904687.1 hE.1 fun c => (w904687.2 c).trans (hE.2 c).symm
  rw [← (hY p).1 g _ w904687, (w406459 g _).1]
  have := hp.1 _ (w636585 p)
  have := hp.2
  linarith

end w439130.E.w999802
