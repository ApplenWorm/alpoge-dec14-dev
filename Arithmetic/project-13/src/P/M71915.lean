import P.M78262

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w903466 w357961.w080701.w849039

namespace w971726

section Word
variable [w439130.w181769.v080436] {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ}

theorem v333374 (hA : w339979 d C) (h₀ : 10 ≤ C₀) (c : ℕ) [w439130.w181769.w488775 (C : ℝ)]
    (w297025 : 36 * c + 183 ≤ w439130.w181769.v080436.be) : ∃ C' : ℕ, C' = 36 * c + 183 ∧
        (∀ᶠ s : Sc in w439130.w181769.v620471,
    ∀ (𝒮 : w439130.w181769.w889322 A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F) (R D : ℝ)
        (w226452 : ∀ p, (𝒮 p).W.M.F)
    (θ : ℝ≥0), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ (w439130.w181769.v594492 s) ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, v050344 (v908891 B.X B.Y) (w226452 p)) → (θ : ℝ) ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * (w439130.w181769.v594492 s) ^ 2) (3 * D + s.lam ^ C') ∧
        w953472 (s.w109547 c) fun p =>
      dist (B.g 6 • A.w420401 p.1 w) ((𝒮 p).v133105 (w831599 B.w864864 (w430135 θ B (w226452 p)))) ≤
          3 * dist (A.w420401 p.1 z) ((𝒮 p).v133105 (w226452 p)) + 20 ∧
        w225675 (w962033 (w430135 θ B (w226452 p))) ≤ 3 * dist (A.w420401 p.1 z) ((𝒮 p).v133105 (w226452 p)) + 20) := by
  obtain ⟨C₁, w382823, pre⟩ := w439130.w181769.w271423 hA h₀ (c + 3)
      (w439130.w181769.v836415 (by intro _ _; omega))
  obtain ⟨C₂, w104022, proj⟩ := w439130.w181769.w625418 (n := n) hA h₀ (c + 3)
      (w439130.w181769.v836415 (by intro _ _; omega))
  set m := C₁ + C₂
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [pre,
    proj,
    w439130.w181769.w073250 (n := n) hA h₀ (c + 3) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w819090 h₀,
    w439130.w181769.w194841 18 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w861565 1 2 (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w028810 1 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w687751 3 m (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w163605 2 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w665127 5 0 c (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w705811]
    with s pre proj w073250 w023496 hl w344057 ht hm w513829 small
        ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D w226452 θ hq hq' w536605 hz hR hD fix hθ
  clear w297025 w382823 w104022
  have h1 : 1 ≤ s.lam := by linarith
  have w857491 : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have w565506 : s.w109547 (c + 3) ≤ 1 := by simpa [Sc.w109547] using anti (Nat.zero_le (c + 3))
  have w000307 : 5 * s.w109547 (c + 3) ≤ s.w109547 c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨w857491 (by omega), w857491 (by omega), by positivity⟩
  have low : 18 ≤ s.lam * (w439130.w181769.v594492 s) ^ 2 :=
      hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * (w439130.w181769.v594492 s) ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), w857491 (show c + 1 ≤ c + 2 by omega), w857491 (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left w344057 (show 0 ≤ s.lam by linarith),
          pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.w048583 B hq hq'] at w536605
  obtain ⟨v, w713781, -, w501282⟩ := pre (fun i => B.g (w074350 i) • z) R D B.I θ (fun _ => hz.g hA _)
    (hR.trans (w857491 (by omega))) hD w536605 hθ
  obtain ⟨u, w330792, -, w929227⟩ := proj 𝒮 (w886509 B.I) v _ _ (fun p => w512847 p.1 (fun i => (w074350 i : ℤ))
    (fun i => B.g (w074350 i) • w226452 p) 6 ⊞₂ θ • w457746 (𝒮 p).W B.I) (w824000 _).1 w713781 (by linarith)
        (by linarith)
  have w325444 : Loc B.w864864 := Loc.w205776 ⟨_, w542097 q B.w688841⟩ _
  obtain ⟨w, w896664, -, w804675⟩ := proj 𝒮 B.w864864 u _ _ (fun p => w430135 θ B (w226452 p)) w325444 w330792 (by linarith)
      (by linarith)
  have w763732 := w073250 𝒮 u _ _ (fun p => w430135 θ B (w226452 p)) w330792 (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (w896664.g hA _).mono (by linarith) (by linarith [step m]),
    (((w501282.v873474 w929227).v873474 w804675).v873474 w763732).mono (by linarith [pos (c + 3)]) ?_⟩
  rintro p ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
  have h₁ := h₁ fun i => (𝒮 p).v133105 (B.g (w074350 i) • w226452 p)
  rw [← Lift.w664140 B hq hq' (w023496 p) _ (fix p), w379801.w046540, w379801.w460046, w379801.w847150,
    w379801.w233226 _ (w085346 (w023496 p))] at h₂
  have w501155 : ∀ g : w328301, dist (A.w420401 p.1 (g • z)) ((𝒮 p).v133105 (g • w226452 p)) =
      dist (A.w420401 p.1 z) ((𝒮 p).v133105 (w226452 p)) :=
    fun g => by rw [w484024, w379801.w787094, _root_.dist_smul]
  simp only [w501155, Fin.sum_univ_three] at h₁
  have h₂ := h₂.trans (add_le_add_left h₁ _)
  rw [w484024, smul_inv_smul]
  exact ⟨by linarith, by linarith [pos (c + 3)]⟩
end Word

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {s : Sc} {n : ℕ}

omit [Fact p.Prime] in
theorem w120442 {m : ℕ} (h : m ≤ n) (E₁ E₂ : w131897 → ZMod (p ^ n)) (c : ℤ) :
    v040221 p m ∘ v642264 E₁ E₂ c = v642264 (v040221 p m ∘ E₁) (v040221 p m ∘ E₂) c := by
  have hr : ∀ x : ZMod (p ^ n), v040221 p m x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) x :=
      fun x => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, v040221]
  funext ω
  simp only [Function.comp, v642264, hr, map_add, map_mul, map_intCast]

theorem w417873 {m : ℕ} [NeZero m] {E : w131897 → ZMod m} {V : w131897 → ℤ} (hE : Loc E) (hV : Loc V)
    (g : w328301) :
    v780494 (fun ω => w205776 g E ω ≠ w398963 m (w205776 g V) ω) = v780494 (fun ω => E ω ≠ w398963 m V ω) :=
  w428642 g (v724198.w863886 hE hV fun e v => e ≠ (v : ZMod m))

theorem w443307 (w100873 : w682060) {w103826 : w630197 p} {lam η : ℝ}
    (S : w379801 w103826 n lam η) {m : ℕ}
    [NeZero m] {X : w131897 → ZMod m} (hX : w369767 X) {i : ℕ} (hi : i ≤ n) {x : w583508 S.W i} (hx : Eqv x)
    {E₀ : w131897 → ZMod (p ^ n)} (h₀ : w648824 s E₀ (w136914 X)) (r : w103826.M.F) (e : ℝ) : ∃ a : S.W.M.F, v050344 X a ∧
      ((∀ E, w648824 s E (w136914 X) → dist r (S.v133105 (x.up n E)) ≤ e) → dist r (S.v133105 a) ≤ e) := by
  have ex : Eqv fun F : w131897 → ZMod (p ^ n) => x (v040221 p i ∘ F) := hx.comp (w884073 hi)
  refine ⟨w831599 X (x.up n E₀), w348128 _ _, fun H => w100873 S hX.1 h₀.1.1 (ex.v062926 h₀.1) fun g hg => ?_⟩
  rw [ex g E₀ h₀.1]
  exact H _ (w019939 h₀ hX.1 (w789936 X) hg)

variable {W : w630197 p} [W.IsDense] {q q' : ℕ} [NeZero q] [NeZero q']

omit [W.IsDense] in
theorem w290947 {j : ℕ} {y : w583508 W (j + 1)} {y' : w583508 W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : w131897 → ZMod (p ^ (j + 1))} (hE : w369767 (v908891 E E₂)) (v : Fin 3) :
    v050344 (v908891 E E₂) (y (v642264 E E₂ ((w074350 v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  w005887 ((hy.v062926 (w926828 hE _).v206528).mono fun ω ω' h => by
      simp only [v642264, Prod.mk.injEq] at h ⊢
      rw [h.1, h.2])
    (((hy'.comp (w884073 (Nat.le_succ j))).v062926 hE.snd).mono (w181844.w240671 _ _))

theorem w379383 (hp : 7 ≤ p) {j : ℕ} (θ : ℝ≥0) {y : w583508 W (j + 1)} {y' : w583508 W j} (hy : Eqv y)
    (hy' : Eqv y')
    {E E₂ : w131897 → ZMod (p ^ (j + 1))} (hE : w369767 (v908891 E E₂)) (g : w328301) :
    g • w480704 θ y y' E E₂ = w480704 θ y y' (w205776 g E) (w205776 g E₂) := by
  rw [w480704, w480704, w619275 hp hE.1 (w290947 hy hy' hE) θ g]
  congr 1
  funext v
  rw [w497732, hy g _ (w926828 hE _).v206528, (hy'.comp (w884073 (Nat.le_succ j))) g _ hE.snd]
  rfl

theorem w409602 (w021920 : w544833) (B : Box q q') (hs : w991617 s (p ^ n) q q')
    (hp : 7 ≤ p) {j : ℕ}
    (hj : j < n) {θ : ℝ≥0} {y : w583508 W (j + 1)} {y' : w583508 W j} (hy : Eqv y) (hy' : Eqv y')
    {a a' : W.M.F} {e : ℝ}
    (ha : ∀ E, w648824 s E (w136914 B.X) → dist a (y.up n E) ≤ 2 * e)
    (ha' : ∀ E, w648824 s E (w136914 B.Y) → dist a' (y'.up n E) ≤ 2 * e)
    (w741467 : v050344 B.X a) (hfa' : v050344 B.Y a') {E : w131897 → ZMod (p ^ n)} (hE : w369767 E)
    (w669738 : v780494 (fun ω => E ω ≠ w398963 _ (w136914 B.w864864) ω) ≤ s.J⁻¹ ^ 4 / 2) :
    ∃ (g : w328301) (E₂ : w131897 → ZMod (p ^ n)), w205776 g B.w864864 = B.w864864 ∧ w369767 (v908891 (w205776 g E) E₂) ∧
      Indep B.Y (v908891 (w205776 g E) B.w864864) ∧ Indep E₂ (v908891 (w205776 g E) B.w864864) ∧
      dist (w430135 θ B (a ⊞₂ a')) (w480704 θ y y' (v040221 p (j + 1) ∘ w205776 g E) (v040221 p (j + 1) ∘ E₂)) ≤
          12 * e := by
  have w287050 := hs.w287994 B 6
  obtain ⟨g, hg, hi₁⟩ := w021920 (T := w248530 B 6) (Z := B.Y) (E := E) w287050.v255836 hE.1
  obtain ⟨H, hH, w110671⟩ := hs.w011594 B.Y w287050.snd
  obtain ⟨g₂, hg₂, hi₂⟩ := w021920 (T := B.Y) (Z := v908891 (w205776 g E) (w248530 B 6)) (E := H) hi₁.symm hH.1
  set E₁ := w205776 g E
  set E₂ := w205776 g₂ H
  have w487534 : Indep E₂ (v908891 E₁ (w248530 B 6)) := w181844.w838602 hi₂ (w181844.w918754 _ _)
  have w698363 : w369767 (v908891 E₁ E₂) :=
    w250976.2 ⟨hE.w205776 g, hH.w205776 g₂,
        (w181844.w667195 w487534 (w181844.w918754 _ _)).symm⟩
  have w442218 := hs.w923158 B
  have w325444 : Loc (w136914 (w248530 B 6)) := w287050.v206528.1.w966344 (w789936 _)
  have h₁ : v780494 (fun ω => E₁ ω ≠ w398963 _ (w136914 (w248530 B 6)) ω) ≤ s.J⁻¹ ^ 4 / 2 := by
    have := w417873 hE.1 w325444 g
    rw [show w205776 g (w136914 (w248530 B 6)) = w136914 (w205776 g (w248530 B 6)) from rfl, show w205776 g (w248530 B 6) =
        w248530 B 6 from hg] at this
    exact this.trans_le w669738
  have h₂ : v780494 (fun ω => E₂ ω ≠ w398963 _ (w136914 B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5 := by
    have := w417873 hH.1 w442218 g₂
    rw [show w205776 g₂ (w136914 B.Y) = w136914 (w205776 g₂ B.Y) from rfl, hg₂] at this
    exact this.trans_le w110671
  have share := hs.share
  have w271445 : 0 ≤ s.J⁻¹ ^ 5 := hs.w147666
  have w088803 : w648824 s E₂ (w136914 B.Y) := ⟨hH.w205776 g₂, h₂.trans (by linarith)⟩
  have hjn : j + 1 ≤ n := hj
  have w445233 : Eqv fun F : w131897 → ZMod (p ^ n) => y (v040221 p (j + 1) ∘ F) := hy.comp (w884073 hjn)
  have label : ∀ v : Fin 3, dist (B.g (w074350 v) • (a ⊞₂ a'))
      (y (v642264 (v040221 p (j + 1) ∘ E₁) (v040221 p (j + 1) ∘ E₂) ((w074350 v : ℤ) - 6)) ⊞₂ y'.up (j + 1)
          (v040221 p (j + 1) ∘ E₂)) ≤
        4 * e := fun v => by
    set F := v642264 E₁ E₂ ((w074350 v : ℤ) - 6)
    have hF : w648824 s F (w136914 (w248530 B (w074350 v))) := by
      refine ⟨(w926828 w698363 _).v206528, ?_⟩
      refine (w181844.w268309 (w181844.w278166 (w181844.w278166 h₁ h₂)
          (hs.w401992 B le_rfl))
        (hs.w401992 B (w634792 v)) fun ω e₁ e₂ => ?_).trans (by linarith)
      simp only [not_or, not_not, w398963] at e₁ e₂ ⊢
      simp only [F, v642264, e₁.1.1, e₁.1.2, e₁.2, e₂]
      push_cast
      ring
    have back := ha _ (hs.w201635 B hF)
    have hu : w369767 (w205776 (B.g (w074350 v))⁻¹ F) := hF.1.w205776 _
    rw [← _root_.dist_smul (B.g (w074350 v)), w445233 _ _ hu, w857777] at back
    rw [w497732, hfa' _ (B.w188252 _), ← w120442 hjn]
    have up' : y'.up (j + 1) (v040221 p (j + 1) ∘ E₂) = y'.up n E₂ := by
      simp only [w583508.up]
      congr 1
      funext ω
      exact w619936 (Nat.le_succ j) hjn _
    rw [up']
    exact (w933315 _ _ _ _).trans (by linarith [ha' E₂ w088803])
  have w412413 : w369767 (v908891 (v040221 p (j + 1) ∘ E₁) (v040221 p (j + 1) ∘ E₂)) :=
      w551233.w289219 hjn hjn w698363
  have w495285 : ∀ v : Fin 3, v050344 (v908891 B.X B.Y) (B.g (w074350 v) • (a ⊞₂ a')) := fun v =>
    w138632 B (w005887 (w741467.mono (w181844.w918754 _ _))
        (hfa'.mono (w181844.w240671 _ _))) _
  refine ⟨g, E₂, hg, w698363, hi₁.symm, w487534, ?_⟩
  have w994276 := w911168 hp (B.w405995 hs.two hs.w352388).1 w412413.1 w495285 (w290947 hy hy' w412413) θ
  simp only [Fin.sum_univ_three] at w994276
  exact w994276.trans (by linarith [label 0, label 1, label 2])

end Prime
end w971726
open w971726

theorem w253893 (w352537 : w826989) (w549977 : w794693)
    (w400991 : w544833)
    (w240814 : w682060) : w971726 := by
  intro K A d C n acc s hn w754179 hC 𝒮 k j B θ v v' R D ς e y y₄ y' hA adm hk hk' hj hθ w573381 hv' hR hD he
      heqv w469651
    hX hY
  obtain ⟨C₁, rfl, box⟩ := w439130.w181769.w508889 (C₀ := 10) hA le_rfl 2
      (w439130.w181769.v836415 (by intro _ _; omega))
  obtain ⟨C₂, rfl, w951711⟩ := v333374 (n := n) (C₀ := 10) hA le_rfl 2
      (w439130.w181769.v836415 (by intro _ _; omega))
  obtain ⟨box, w951711, sizes, w023496, hl, ht, w513829, small, -, -, pos, anti⟩ :=
      w439130.w181769.w412563.1
    (box.and <| w951711.and <| (w439130.w181769.w186729 n le_rfl).and <|
        (w439130.w181769.w819090 le_rfl).and <|
      (w439130.w181769.w194841 3 (w439130.w181769.w056155 (by norm_num))).and <|
      (w439130.w181769.w028810 1 (w439130.w181769.w056155 (by norm_num))).and <|
      (w439130.w181769.w687751 3 8 (w439130.w181769.w056155 (by norm_num))
          (w439130.w181769.v836415 (by intro _ _; omega))).and <|
      (w439130.w181769.w665127 2 0 1 (w439130.w181769.w056155 (by norm_num))).and w439130.w181769.w705811)
          s adm.ok
  obtain ⟨-, -, -, -, -, -, w260096, w463900⟩ := w549977 adm
  have hjn : j + 1 ≤ n := hj
  have h1 : 1 ≤ s.lam := by linarith
  have hJ1 : 1 ≤ s.J := by nlinarith [one_le_pow₀ (n := 8) h1]
  have sz : ∀ p : w353565 10 s.J, w991617 s (((p.1 : ℕ)) ^ n) (s.v115716 n 10 k) (s.v115716 n 10 1) :=
      fun p => sizes p 1 k le_rfl (by omega)
  have two := Sc.w361384 s n 10 k
  have w352388 := Sc.w361384 s n 10 1
  have uXY := B.w405995 two w352388
  have hat : ∀ p : w353565 10 s.J, 2 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 / 2 := fun p => by
    linarith [(sz p).share, (sz p).w147666]
  have mono : Monotone fun i => (s.v115716 n 10 i : ℝ) := monotone_nat_of_le_succ fun i => by
    have := w260096 i
    have : (1 : ℝ) ≤ s.J ^ 45 := one_le_pow₀ hJ1
    nlinarith [(s.v115716 n 10 i).cast_nonneg (α := ℝ)]
  have w823810 : 0 ≤ Real.log (size n s 0) :=
      Real.log_nonneg (by exact_mod_cast (Sc.w361384 s n 10 _).trans' one_le_two)
  have w536605 : Real.log (s.v115716 n 10 k) + Real.log (s.v115716 n 10 1) ≤ w439130.w181769.v594492 s ^ 2 := by
    have l₁ := Real.log_le_log (by show (0 : ℝ) < s.v115716 n 10 k; exact_mod_cast (show 0 < s.v115716 n 10
                                     k by omega)) (mono (show k ≤ 3 * n + 51 - 0 by omega))
    have l₂ := Real.log_le_log (by show (0 : ℝ) < s.v115716 n 10 1; exact_mod_cast (show 0 < s.v115716 n 10
                                     1 by omega)) (mono (show 1 ≤ 3 * n + 51 - 0 by omega))
    have : (1 : ℝ) ≤ n := by exact_mod_cast adm.order
    nlinarith
  have w481399 : ∀ p : w353565 10 s.J, ∃ a : (𝒮 p).W.M.F, v050344 B.X a ∧ ((∀ E, w648824 s E (w136914 B.X) →
      dist (A.w420401 p.1 v) ((𝒮 p).v133105 ((y p).up n E)) ≤ e) → dist (A.w420401 p.1 v) ((𝒮 p).v133105 a) ≤
          e) := fun p => by
    obtain ⟨E₀, w636585, hpr⟩ := (sz p).w104601 B.X uXY.v206528
    exact w443307 w240814 (𝒮 p) uXY.v206528 hjn (heqv p).1
        ⟨w636585, hpr.trans (by linarith [(sz p).share, (sz p).w147666])⟩ _ e
  have w433060 : ∀ p : w353565 10 s.J, ∃ a : (𝒮 p).W.M.F, v050344 B.Y a ∧ ((∀ E, w648824 s E (w136914 B.Y) →
      dist (A.w420401 p.1 v') ((𝒮 p).v133105 ((y' p).up n E)) ≤ e) → dist (A.w420401 p.1 v') ((𝒮 p).v133105 a) ≤
          e) := fun p => by
    obtain ⟨E₀, w636585, hpr⟩ := (sz p).w011594 B.Y uXY.snd
    exact w443307 w240814 (𝒮 p) uXY.snd hj.le (heqv p).2
        ⟨w636585, hpr.trans (by linarith [(sz p).share, (sz p).w147666])⟩ _ e
  choose a fa w173738 using w481399
  choose a' fa' na' using w433060
  have w001209 : ∀ p, v050344 (v908891 B.X B.Y) (a p ⊞₂ a' p) := fun p =>
    w005887 ((fa p).mono (w181844.w918754 _ _)) ((fa' p).mono (w181844.w240671 _ _))
  have w079641 : 9 ≤ s.lam ^ 2 := by nlinarith
  have w710860 : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
  obtain ⟨z, w813944, -, w216861⟩ := box v v' R R D D w573381 hv' (by linarith) (by linarith) (by linarith)
      (by linarith)
  obtain ⟨w, w896664, w798365⟩ := w951711 𝒮 B z _ _ (fun p => a p ⊞₂ a' p) θ two w352388 w536605 w813944 (by nlinarith)
    (by rw [show 3 * 2 + 2 = 8 from rfl]; linarith) w001209 hθ
  have lt := one_le_pow₀ (n := 2) ht
  have w497427 : s.lam ^ 9 ≤ s.lam ^ 255 := pow_le_pow_right₀ h1 (by norm_num)
  refine ⟨B.g 6 • w, fun p => w831599 B.w864864 (w430135 θ B (a p ⊞₂ a' p)),
      (w896664.g hA _).mono (by nlinarith [mul_le_mul hl lt (by norm_num) (by linarith)])
    (by rw [show 3 * 2 + 2 = 8 from rfl, show 36 * 2 + 183 = 255 from rfl]; nlinarith
          [pow_succ s.lam 8,
              mul_le_mul_of_nonneg_left hl (pow_nonneg (by linarith : (0 : ℝ) ≤ s.lam) 8)]),
                  fun p => w348128 _ _, (((w216861.v873474 w798365).v873474 hX).v873474 hY).mono
    (by rw [pow_zero, mul_one] at small; linarith) fun p ⟨⟨⟨hz, hw⟩, hx⟩, hy⟩ => ?_⟩
  have w381718 : s.w109547 2 ≤ 1 := by simpa [Sc.w109547] using anti (Nat.zero_le 2)
  have w833574 : dist (A.w420401 p.1 z) ((𝒮 p).v133105 (a p ⊞₂ a' p)) ≤ 2 * e + 1 := by
    rw [w379801.w046540]
    linarith [dist_triangle (A.w420401 p.1 z) (A.w420401 p.1 v ⊞₂ A.w420401 p.1 v')
        ((𝒮 p).v133105 (a p) ⊞₂ (𝒮 p).v133105 (a' p)),
      w933315 (A.w420401 p.1 v) (A.w420401 p.1 v') ((𝒮 p).v133105 (a p)) ((𝒮 p).v133105 (a' p)), w173738 p hx,
          na' p hy]
  have w159705 := (w469651 p)
  have w925231 : ∀ E, w648824 s E (w136914 B.X) → dist (a p) ((y p).up n E) ≤ 2 * e := fun E hE => by
    rw [← w379801.w739804 (𝒮 p)]
    linarith [dist_triangle_left ((𝒮 p).v133105 (a p)) ((𝒮 p).v133105 ((y p).up n E)) (A.w420401 p.1 v),
        hx E hE, w173738 p hx,
      dist_comm (A.w420401 p.1 v) ((𝒮 p).v133105 (a p))]
  have w057469 : ∀ E, w648824 s E (w136914 B.Y) → dist (a' p) ((y' p).up n E) ≤ 2 * e := fun E hE => by
    rw [← w379801.w739804 (𝒮 p)]
    linarith [dist_triangle_left ((𝒮 p).v133105 (a' p)) ((𝒮 p).v133105 ((y' p).up n E)) (A.w420401 p.1 v'),
        hy E hE, na' p hy,
      dist_comm (A.w420401 p.1 v') ((𝒮 p).v133105 (a' p))]
  have w305471 := fun E : w131897 → ZMod ((p.1 : ℕ) ^ n) => w409602 (E := E) w400991 B (sz p)
      (w023496 p) hj (θ := θ) (heqv p).1 (heqv p).2 w925231 w057469 (fa p) (fa' p)
  refine ⟨?_, fun E' E₂' w745764 => ?_, fun E hE hpr => ?_⟩
  · rw [w484024]
    exact hw.1.trans (by linarith)
  · obtain ⟨E₀, w636585, hpr⟩ := (sz p).w104601 (w248530 B 6) ((sz p).w287994 B 6).v206528
    obtain ⟨g, E₂, -, w412413, -, -, hn⟩ := w305471 E₀ w636585 (hpr.trans (hat p))
    obtain ⟨h, rfl, rfl⟩ := w369767.w058781 (w551233.w289219 hjn hjn w412413) w745764
    rw [← w379383 (w023496 p) θ (heqv p).1 (heqv p).2 (w551233.w289219 hjn hjn w412413),
        (w406459 _ _).1]
    linarith [w188791 (w480704 θ (y p) (y' p) (v040221 (p.1 : ℕ) (j + 1) ∘ w205776 g E₀)
        (v040221 (p.1 : ℕ) (j + 1) ∘ E₂))
      (w430135 θ B (a p ⊞₂ a' p)), dist_comm (w480704 θ (y p) (y' p) (v040221 (p.1 : ℕ) (j + 1) ∘ w205776 g E₀)
               (v040221 (p.1 : ℕ) (j + 1) ∘ E₂))
      (w430135 θ B (a p ⊞₂ a' p)), hw.2]
  · obtain ⟨g, E₂, hg, w412413, iY, w487534, hn⟩ := w305471 E hE hpr
    have w656764 := w551233.w289219 hjn hjn w412413
    have hu : v050344 (v908891 B.Y (w248530 B 6)) (w430135 θ B (a p ⊞₂ a' p)) := by
      have : v050344 (w886509 B.I) (w430135 θ B (a p ⊞₂ a' p)) := by
        rw [Lift.w664140 B two w352388 (w023496 p) θ (w001209 p)]
        exact w348128 _ _
      exact this.mono (w181844.w161581 (B.w945478 two w352388).2 (w439954 B 6))
    have hc := (w604824 (w023496 p) w656764.1 (w290947 (heqv p).1 (heqv p).2 w656764) θ).mono
      (w181844.w810160 (w181844.w240671 _ _) (w181844.w918754 _ _))
    have w401054 := w507686 iY (w181844.w240671 _ _) hu
    have w181725 := w507686 (E := v040221 (p.1 : ℕ) (j + 1) ∘ w205776 g E) (V := v040221 (p.1 : ℕ) (j + 1) ∘ E₂)
        (w181844.w838602 w487534 fun ω ω' h => congrArg (v040221 (p.1 : ℕ) (j + 1)) h)
      (fun ω ω' h => congrArg (v040221 (p.1 : ℕ) (j + 1)) (congrArg Prod.fst h)) hc
    have w033666 : Eqv fun F : w131897 → ZMod ((p.1 : ℕ) ^ n) => y₄ p (v040221 (p.1 : ℕ) (j + 1) ∘ F) :=
        (w469651 p).1.comp (w884073 hjn)
    have key : dist (w831599 B.w864864 (w430135 θ B (a p ⊞₂ a' p))) (y₄ p (v040221 (p.1 : ℕ) (j + 1) ∘ w205776 g E)) ≤
        12 * e := by
      rw [(w469651 p).2 _ _ w656764, ← w401054, w480704, ← w181725]
      exact (w207485 _ _ _).trans hn
    rw [← _root_.dist_smul g, w348128 _ _ g hg]
    exact (w033666 g E hE).symm ▸ key
end w439130.E.w999802
