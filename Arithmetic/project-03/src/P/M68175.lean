module
public import P.M72355
import all P.M08575
import all P.M47456

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.v819237
open w903466 v767560 w080701 w159237
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {D : v873289 W} {η l : ℝ} {G : w583508 W j} [W.IsDense]
  {O : w787681 D η l G} (h : w080701.w478944 p η l) (hG : w767388 D η l j G) {c : ℝ≥0} {γ : ℝ → ℝ≥0} {q : w583508 W (j + 1)}

abbrev w417174 (p j : ℕ) : w131897 → ZMod (p ^ (j + 1)) := w864189 (v099498 (1 : w234091 p j) 0)
abbrev w679729 (p j : ℕ) : w131897 → ZMod (p ^ (j + 1)) := w864189 (v099498 (1 : w234091 p j) 1)

theorem w807657 (X Y : w131897 → ZMod (p ^ (j + 1))) : w339665 X Y ((0 : ZMod p) : OnePoint (ZMod p)) = X := by
  simp [w339665]
theorem w636689 (X Y : w131897 → ZMod (p ^ (j + 1))) :
    w339665 X Y ((1 : ZMod p) : OnePoint (ZMod p)) = fun ω => X ω + Y ω := by
  simp [w339665, ZMod.val_one]
theorem w440615 : w544493 j ((0 : ZMod p) : OnePoint (ZMod p)) = w135277 (v099498 (1 : w234091 p j) 0) := by simp [w544493, w159237.v231836, w990774]

include h hG
theorem w500985 (hq : O.Lift c γ q) {s : OnePoint (w702044 p)} (hs : s ∉ w592841 p ∨ ∃ t, v343061 p t = s) :
    let z := w741632 (q (w417174 p j)) (q (fun ω => w417174 p j ω + w679729 p j ω) ⊞₂ c • G.up (j + 1) (w679729 p j)) (q (w679729 p j))
    w926984 p (w592841 p) z s ∈ w996485 G 1 ∧ O.w779923 (w926984 p (w592841 p) z s) = w354868 O γ s ⊞₂ (c + c) • V' O 1 := by
  have mid := w444096 h hG hq (g := 1) rfl (1 : ZMod p)
  rw [w181664, w501155, w636689] at mid
  exact w482450 h hG hq.w740982 rfl (w440615 (p := p) ▸ w074154 h hG hq 1) mid (w172941 h hG hq 1) (add_zero _)
    (by rw [zero_add]) hs

theorem w469351 (hq : O.Lift c γ q) {s : OnePoint (w702044 p)} (hs : s ∉ w592841 p ∨ ∃ t, v343061 p t = s) :
    let z := w741632 (q (w417174 p j) ⊞₂ c • G.up (j + 1) (w679729 p j)) (q fun ω => w417174 p j ω + w679729 p j ω) (q (w679729 p j))
    w926984 p (w592841 p) z s ∈ w996485 G 1 ∧ O.w779923 (w926984 p (w592841 p) z s) = w354868 O γ s ⊞₂ (c + c) • V' O 1 := by
  obtain ⟨g, f⟩ := w220750 (1 : w234091 p j) (1 : ZMod p)
  have mid := w444096 h hG hq (g := g) f.span (0 : ZMod p)
  have fst := w074154 h hG hq g
  have snd := w172941 h hG hq g
  rw [w181664, w501155, w807657] at mid
  rw [f.line, f.w863929, w636689] at fst
  rw [f.w212481, f.w838710] at snd
  exact w482450 h hG hq.w740982 f.span mid fst snd (add_zero _) (by rw [add_zero]) hs

theorem w671180 (hq : O.Lift c γ q) (s : ZMod p) :
    let u := (q (w417174 p j) ⊞₂ q (w679729 p j)) ⊞₂ w181664 q (fun E => c • G.up (j + 1) E) 1 s
    u ∈ w996485 G 1 ∧
      O.w779923 u = O.Z.F (γ + γ) (w544493 j s) ⊞₂ O.Z.F γ (w544493 j OnePoint.infty) ⊞₂ (c + c) • V' O 1 := by
  have flat : w181664 q q 1 (s : OnePoint (ZMod p)) = q (w417174 p j) ⊞₂ q (w679729 p j) := by
    simpa only [nsmul_eq_mul, w181664, w501155, w339665, w734374] using
      (hq.mono h hG hq le_rfl fun _ _ => le_rfl).v246168 hq.w228972.eqv hq.w228972.eqv s.val (w533845 1)
  obtain ⟨mem, w779923⟩ := w893720 h hG hq hq 1 (s : OnePoint (ZMod p))
  obtain ⟨mem', w797981⟩ := w838495 h hG hq 1 (s : OnePoint (ZMod p))
  have ind := w309234 (w618105 (1 : w234091 p j)) (s : OnePoint (ZMod p))
  have d₀ := ind.ne_zero 0
  have d₁ := ind.ne_zero 1
  have F₀ := O.w721076 h hG 1 hq.w740982 d₀
  have w748276 := (w243425 (w864353 O.Z d₀) (w864353 O.Z d₁)
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact O.Z.w219161 ha hb ind)
    ⟨γ, hq.w740982, rfl⟩ ⟨γ, hq.w740982, rfl⟩ ⟨γ, hq.w740982, rfl⟩ (w864353 O.Z d₁).zero).2.2
  have prod := (O.w561948 h hG ((O.w738910 h hG 1).box _ F₀ _ (O.w721076 h hG 1 hq.w740982 d₁)) F₀ c c c c).2
  rw [w360789, w360789, ← O.Z.w793539 hq.w740982 hq.w740982 d₀] at w748276
  rw [← w658576, w224828] at prod
  rw [← flat]
  refine ⟨w160238.w314685 (mem.box h hG mem'), ?_⟩
  rw [O.w500710 h hG (w160238.w314685 mem) (w160238.w314685 mem'), w779923, w797981, w661912 _ (c • V' O 1), w661912 _ (c • V' O 1)]
  exact prod.trans ((w661912 _ _).trans (congrArg (· ⊞₂ _) w748276))

theorem w620530 (s : ZMod p) :
    let γ := (lo η l).toNNReal • w609296 η l
    dist (w344779 O γ 1 (w752374 p) s) (O.Z.F (γ + γ) (w544493 j s) ⊞₂ O.Z.F γ (w544493 j OnePoint.infty)) ^ 2 ≤
      2 * (η * l) ^ 2 * v489123 η := by
  intro γ
  have hγ : w485894 p γ := (w856684 η l).smul _
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * (1 : ℝ≥0) * w609296 η l μ := fun μ => by
    simp [γ, Real.coe_toNNReal _ (w970058 h).le]
  have three : 2 * Real.exp (v489123 η) ≤ (w752374 p).card * ((1 : ℝ≥0) : ℝ) := by
    rw [w087446]
    push_cast
    linarith [h.w433810.2.2, h.w173977]
  have w740982 := w308274 h le_rfl three eγ
  have ind := w309234 (w618105 (1 : w234091 p j)) (s : OnePoint (ZMod p))
  have on := w144198 hγ (w752374 p).card
  have off := w336957 hγ
  have size : 0 ≤ η * l := mul_nonneg h.w512593.le (by linarith [h.w079641])
  have w579066 : 0 ≤ v489123 η := by linarith [h.w433810.1, h.w512593]
  have w305471 : ∀ μ, |(μ - lo η l) * w609296 η l μ| ≤ η * l * w609296 η l μ := fun μ => by
    by_cases hw : μ ∈ w247121 η l
    · rw [w486056 hw, NNReal.coe_one, mul_one, mul_one, abs_of_nonneg (sub_nonneg.2 hw.1.le)]
      have := hw.2
      rw [v579514] at this
      rw [lo]
      linarith
    · simp [w974938 hw]
  have b₀ := w153329 O.Z (O.v008408 h hG) h (ind.ne_zero 0) on (hγ.add hγ) size fun μ _ => by
    refine (w305471 μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    rw [(w740982 μ).2.1, Pi.add_apply, NNReal.coe_add, eγ, w087446]
    push_cast
    ring
  have b₁ := w153329 O.Z (O.v008408 h hG) h (ind.ne_zero 1) off hγ size fun μ _ => by
    refine (w305471 μ).trans_eq' (congrArg _ ?_)
    rw [(w740982 μ).2.2, eγ]
    push_cast
    ring
  rw [w269544 hγ 1 _ (fun μ _ => (w740982 μ).1)]
  refine (w484499 O.Z ind on off (hγ.add hγ) hγ).trans_le
    ((add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2) (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt w579066]
  ring

theorem w132242 (hq : O.Lift (lo η l).toNNReal ((lo η l).toNNReal • w609296 η l) q) (s : ZMod p) :
    let y : w583508 W (j + 1) := fun E => (lo η l).toNNReal • G.up (j + 1) E
    dist (w926984 p (w592841 p) (w741632 (q (w417174 p j)) (q (fun ω => w417174 p j ω + w679729 p j ω) ⊞₂ y (w679729 p j)) (q (w679729 p j)))
      (v343061 p s)) ((q (w417174 p j) ⊞₂ q (w679729 p j)) ⊞₂ w181664 q y 1 s) ^ 2 ≤ 2 * (η * l) ^ 2 * v489123 η := by
  obtain ⟨mem, w779923⟩ := w500985 h hG hq (.inr ⟨(s : OnePoint (ZMod p)), rfl⟩)
  obtain ⟨mem', w797981⟩ := w671180 h hG hq s
  have T := v224196 O h hG 1
  intro y
  rw [← O.w202994 h hG mem mem', w779923, w797981, w862465, T.w933315 (w014851 h hG hq.w740982 1 _ _)
    (T.w365343 (w931390 O h hG 1 (hq.w740982.add hq.w740982) (w590469 _ _)) (w931390 O h hG 1 hq.w740982 (w590469 _ _)))]
  exact w620530 h hG s

end w357961.w560388.v819237
