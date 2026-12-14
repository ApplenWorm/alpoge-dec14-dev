import P.M95823
import P.M10970
import P.M04426
import P.M23844
import P.M54464

set_option autoImplicit false
noncomputable section
namespace w837530.C
open w581521 w581521.w063846 Matrix MvPolynomial Complex Filter Topology w399838 w399838.v999912 w399838.v999912.w862732
open w299695 (w476770 w548221)
open w299695.w061498 (w729416 w927711 w789916 w250940 w954601 w936598 w128497 w284301 w078571 w709032 w854623 w080211)
open w399838.v999912.w839784 (w467740 w857780 v558972 w947202)
open w399838.v999912.w615762 (w053045)

def w823596 (D : w063846) {κ : Type} (θ : w295602 D.n ℝ → κ → ℂ) (R : ℕ) (𝔉 : w295602 D.n ℝ → Prop) : Prop := ∃ a ≤ R, ∃ (w : V a → w295602 D.n ℝ) (u : V a → κ → ℂ),
  (∀ y, 𝔉 y → y ∈ w '' w720778 a) ∧ (∀ z ∈ w720778 a, w z ∈ D.X ∧ (∀ i, AnalyticAt ℂ (fun z => D.co D.y₀ (w z) i) z) ∧
    (∀ i, AnalyticAt ℂ (u · i) z) ∧ w810138.w478944 (u z) (θ (w z)) ∧ ∀ᶠ x in 𝓝[≠] z, w x ≠ w z) ∧
  ∀ (J : Type) [Fintype J] [DecidableEq J] (L : List (w920401.w523590 J)) z c b, R ≤ b → w053045 L z b → w548221 L c b → ∃ L', (∀ u ∈ L, u ∈ L') ∧
    w920401.w451596 (A 6 b) L' ∧ w548221 L' (c + 7) (A 6 b) ∧ (∀ i, w476770 L' (A 6 b) fun t => u (z t) i) ∧ ∀ i, w476770 L' (A 6 b) fun t => D.co D.y₀ (w (z t)) i
structure w056596 {α : Type} (C : (α → Prop) → ℕ → Prop) : Prop where
  un : ∀ (ι : Type) [Fintype ι] (𝔉 : ι → α → Prop) c k, (∀ i, C (𝔉 i) c) → Fintype.card ι ≤ k → C (fun y => ∃ i, 𝔉 i y) (k * c)
  up : ∀ 𝔉 w473497 c c', C 𝔉 c → (∀ y, w473497 y → 𝔉 y) → c ≤ c' → C w473497 c'
theorem w633428 {J : Type} [Fintype J] [DecidableEq J] {L : List (w920401.w523590 J)} {c b b' : ℕ} (h : w548221 L c b) (l : b ≤ b') : w548221 L c b' :=
  fun κ _ _ n e S H P u => h κ n e S H P (l.trans u)
variable {D : w063846} {a b r q R Z M c₀ : ℕ} {O : Set (w295602 D.n ℝ)} {ψ : w295602 D.n ℝ → V r}
  {G : w295602 D.n ℝ → w290106 D.n q} {G' : w295602 D.n ℝ → w290106 q D.n} {S₀ : w892880 q} {S₁ : w290106 q D.n} {φ : V a → V r}

theorem w486391 (H : w947202) {J : Type} [Fintype J] [DecidableEq J] {L : List (w920401.w523590 J)} {c : ℕ} (B : w524132 b) (n : D.n ≤ b)
    (no : w920401.w451596 (A 3 b) L) (w484959 : w548221 L c (A 3 b)) {P : (J → ℝ) → w427199 D.n ℂ} {y : (J → ℝ) → w295602 D.n ℝ} (w : ∀ i j, w476770 L (A 3 b) fun t => P t i j)
    (s : ∀ t, P t * D.v132842 D.y₀ = P t ∧ w467740 (P t) (y t)) : ∃ L', (∀ u ∈ L, u ∈ L') ∧ w920401.w451596 (A 6 b) L' ∧ w548221 L' (c + 1) (A 6 b) ∧
      ∀ i, w476770 L' (A 6 b) fun t => D.co D.y₀ (y t) i := by
  obtain ⟨_, K, pt, β, d1, -, d3⟩ := w839784.v202846 H D
  have w113447 := fun t => (d3 (P t)).2 _ (s t).1 (s t).2
  have e : ∀ t, D.co D.y₀ (y t) = β (K.Λ (v558972 (w857780 (P t)))) := fun t => by
    obtain ⟨v, m, k⟩ := (w113447 t).2
    rw [w467740.eq H ((d3 _).1 (w113447 t)) (s t).2, ← k, K.w464246.2, (d1 v m).2.1]
  have w247127 : ∀ i j, w476770 L (A 3 b) fun t => w964983.P.v879687 (D.v132842 D.y₀) (P t) i j := fun i j => w250940 (w927711
    (w284301 (w284301 (P := fun _ => D.v132842 D.y₀) (fun _ _ => w729416 0 _) w) (Q := fun _ => D.v132842 D.y₀) (fun _ _ => w729416 0 _) i j) (by omega)) (w729416 _ _)
  have w809400 : Fintype.card (Fin D.n) * A 3 b ≤ A 4 b := w693945.v665522 B ((Fintype.card_fin _).trans_le (w693945.v381367 n)) le_rfl
  have w560602 : A 3 b ≤ A 4 b := w693945.w743159 (by decide)
  have w531508 : A 4 b + A 4 b ≤ A 5 b := w693945.ad B le_rfl le_rfl
  have w142267 : 16 + A 5 b ≤ A 6 b := w693945.ad B (w693945.w220534 B (by decide)) le_rfl
  obtain ⟨L', l1, w079641, w166225, w285968⟩ := w854623 w299695.w933413.w196227 w299695.w933413.w638166 (B := A 6 b) (by omega) (by omega) (w927711 (w078571 w247127) w809400)
    (fun t => (w113447 t).1) (w080211 no w560602) (w633428 w484959 (by omega))
  refine ⟨L', l1, w080211 w166225 (by omega), w285968, fun i => ?_⟩
  have : ∀ t, D.co D.y₀ (y t) i = ∑ p, β (K.Λ fun j => if p = j then 1 else 0) i * v558972 (w857780 (P t)) p := fun t =>
    (congrFun ((e t).trans ((β.comp K.Λ).toLinearMap.pi_apply_eq_sum_univ _)) i).trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun p _ => mul_comm _ _))
  simp only [this]
  exact w128497 _ fun p => w936598 _ (w927711 (w954601 w079641 (w789916 l1 (w284301 w (w709032 w247127) p.1 p.2))) (by omega))
theorem w681394 {y} {g : w290106 D.n q} (m : y ∈ D.X) (f : w559729 D S₀ S₁ y g) : w467740 (g * S₁) y := by
  choose u hu using fun j => (f.2.1 (D.v132842 y *ᵥ Pi.single j 1)).1 (by rw [mulVec_mulVec, w964983.P.w529629 m])
  exact ⟨m, ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans ((f.2.1 _).2 ⟨v, rfl⟩), (of u)ᵀ,
    Matrix.ext fun i j => (congrFun (hu j) i).trans (by simp)⟩

section
variable (H : w947202) (ho : v568754.w444342) (w942977 : w153551) (w384715 : w976268) (un : w460411) (no : w759576) (w557745 : v999912.w943397) (w375114 : w675701)
  {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (M0 : 0 < M) (w654583 : 3 ∣ M) (bs : D.Base M θ 𝒯)
  {s : ℕ} {ζ : V s} {F : ℕ → ℕ} (o : w580223 ζ F) (g : w207321 D b)
include H ho w942977 w384715 un no w557745 w375114 M0 w654583 bs o g
section
variable (l : b ≤ R) (w512847 : A 9 (F^[2] R) ≤ Z) (ac : w751243 D M θ ζ b O ψ) (fr : w196953 D M b O ψ G G' S₀ S₁)
include l w512847 ac fr
theorem v382616 (c : v476208 ζ R 1000 φ) (mp : Set.MapsTo φ (w544874 1000 a) (ψ '' O)) : ∃ 𝔉 : _ → Prop,
    (∀ γ ∈ D.w499190 M, w823596 D θ Z fun x => 𝔉 (v089970 γ x)) ∧ ∀ x ∈ w231743 a, ∃ w ∈ O, 𝔉 w ∧ w987681 (A 8 (F^[2] R)) w ∧ ψ w = φ x := by
  obtain ⟨K, -⟩ := H.w130284 D
  have w464246 := c.1.w464246
  have w459012 : w524132 R := le_trans g.w942729.1 l
  have gp : ∀ k, ∀ x ∈ w544874 900 a, ‖φ x k‖ * ∏ j, ‖x j‖ ^ R ≤ (F^[2] R : ℕ) := fun k =>
    w942977 s ζ F R o w459012 a c.1.1 (φ · k) (fun x u => analyticAt_pi_iff.1 (w464246 x u) k) (c.1.w412269 k)
  have w106687 : R ≤ F^[2] R := w844177 o (j := 0) zero_le_two R
  generalize F^[2] R = S at gp w106687 w512847
  obtain ⟨⟨w604354, -, m, w566685, f, w408590, w412269, hk⟩, im⟩ := c
  choose ι hι using hk
  have B : w524132 S := le_trans w459012 w106687
  have w826752 := l.trans w106687
  have w253057 := g.w942729.2.1.trans w826752
  have w802905 : (1 : V a) ∈ w231743 a := fun j => ⟨one_ne_zero, norm_one.le⟩
  obtain ⟨y₀, u₀, e₀⟩ := mp (w952040 (by norm_num) w802905)
  obtain ⟨γ, hγ, w430765⟩ := ac.w305471 y₀ u₀
  obtain ⟨y, T, p, w253539, e⟩ := w384715 D M κ θ 𝒯 M0 w654583 bs s ζ b r O ψ a φ ac w464246 mp _ (ac.inv γ hγ y₀ u₀).1 ((ac.inv γ hγ y₀ u₀).2.trans e₀)
  have n0 : ‖y 0‖ ≤ A 3 S := by
    have n1 : ‖ψ y₀‖ ≤ S := e₀ ▸ (pi_norm_le_iff_of_nonneg S.cast_nonneg).2 fun k => by simpa using gp k 1 (w952040 (by norm_num) w802905)
    have := w631615 (b := b) (B := S) (C := A 3 S) (norm_nonneg (ψ y₀)) le_rfl le_rfl (le_trans (by decide) B) (by simpa using n1) (by simp)
      (w693945.w857491 B (w693945.v665522 B (w693945.v381367 w826752) (w693945.v665522 B (j := 0) (w693945.w220534 B (by decide)) le_rfl)) (w693945.v381367 w826752)) (w693945.v665522 B (w693945.v381367 w826752) (w693945.v381367 le_rfl))
    rw [add_zero, mul_zero, Real.exp_zero, mul_one] at this
    exact w253539 ▸ w430765.trans this
  obtain ⟨N, w110838, hT, gy⟩ := un D M (A 3 S) a y T (w833493 g (w693945.v381367 w826752)) (w693945.v381367 (w604354.trans w106687)) p n0
  rw [w693945.w400815] at w110838 hT gy
  have hψ : ∀ z ∈ w229600 (3 / 4) a, ∀ k, ψ (y z) k = f (w221971 z) (ι k) := fun z u k => (congrFun (e z (v379739 u)).2 k).trans (hι k _ (w032966 u))
  have w457948 : v974137 (A 9 S) (fun z => G (y z)) (fun z => G' (y z)) fun j => w964983.v930430 D (T j) :=
    w464948 K p (fun z u => (e z u).1) fr (fun j => ⟨(hT j).1 ▸ w100586 (w110838.2.2 j j j).2, w410405 (hT j).2 (w693945.w743159 (by decide))⟩)
      ⟨w693945.v381367 (w604354.trans w106687), w693945.v381367 w253057, w693945.v381367 (fr.w499379.1.trans w826752)⟩ fun z u v =>
      w631615 (B := A 6 S) (norm_nonneg _) (norm_nonneg _) (Finset.sum_nonneg fun j _ => w764676 u j) (w693945.w220534 B (by decide))
        ((gy z u).trans (w025051 u v (w693945.v665522 B (w693945.w743159 (by decide)) (w693945.w857491 B (w693945.w220534 B (by decide)) le_rfl)) (w693945.w743159 (by decide))))
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => (e z (v379739 u)).2 ▸
          w586834 u (gp k _ (w925788 u)) (w693945.v381367 le_rfl) (w693945.v665522 B (w693945.w220534 B (by decide)) (w693945.v381367 w106687)))
        (w693945.w857491 B (w693945.v665522 B (w693945.v381367 w826752) (w693945.v665522 B (w693945.w220534 B (by decide)) le_rfl)) (w693945.v381367 w826752)) (w693945.v665522 B (w693945.v381367 w826752) (w693945.w743159 (by decide)))
  have fl : ∀ z ∈ w229600 (3 / 4) a, w559729 D S₀ S₁ (y z) (G (y z)) := fun z u => (fr.fl _ (e z (v379739 u)).1).2
  obtain ⟨w603763, hn⟩ := no D M _ _ a q y T N _ _ S₀ S₁ (w833493 g (w693945.v381367 w826752)) p (n0.trans (Nat.cast_le.2 (w693945.w743159 (by decide)))) w110838
    (fun j => (hT j).1) w457948 fl
  obtain ⟨Γ, w614768, hΓ⟩ := fr.w656176
  rw [w693945.w400815] at hn
  obtain ⟨ι₀, h₀⟩ := ac.w456816
  have w621237 : S ≤ Z := (w693945.v381367 le_rfl).trans w512847
  refine ⟨(· ∈ y '' w720778 a), fun δ hδ => ?_, fun x u => ?_⟩
  · have w109143 : w323984 D.L D.y₀ δ⁻¹ := (((w581521.L.w229411 D M).1 _).1 (inv_mem hδ)).1
    have w125775 := fun z (u : z ∈ w720778 a) => p.2.1 (v379739 (w279451 u))
    refine ⟨a, (w604354.trans w106687).trans w621237, fun z => v089970 δ⁻¹ (y z), fun z i => f (w221971 z) (ι (ι₀ i)),
      fun x ⟨z, u, k⟩ => ⟨z, u, (congrArg (v089970 δ⁻¹) k).trans (w541884.w601501 δ x)⟩, fun z u => ⟨v286093.w688049 w109143 (w125775 z u), fun i => ?_,
        fun i => analyticAt_pi_iff.1 ((w408590.1 _ (w032966 (w279451 u))).comp (w762045 z)) _, ?_, ?_⟩, fun J _ _ L z c b' hb w007793 w484959 => ?_⟩
    · obtain ⟨χ, w456038, w475049⟩ := ((ho D).2.1 _ (((ho D).2.1 (fun y => D.co D.y₀ y i)
        ⟨(· i), (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩).2.2 _ w109143)).2.1
      exact w893797 K p (v379739 (w279451 u)) (g := fun x => D.co D.y₀ (v089970 δ⁻¹ x) i) ⟨χ, w456038 _ ⟨_, w125775 z u, rfl⟩, eventually_mem_nhdsWithin.mono w475049⟩
    · obtain ⟨c, c0, k⟩ := h₀ _ (e z (v379739 (w279451 u))).1
      obtain ⟨c', c1, k'⟩ := (bs.sep _ (w125775 z u) _ (v286093.w688049 w109143 (w125775 z u))).2 ⟨_, inv_mem hδ, rfl⟩
      exact ⟨c' * c, mul_ne_zero c1 c0, funext fun i => by
        rw [k', Pi.smul_apply, Pi.smul_apply, k, hψ z (w279451 u), smul_eq_mul, smul_eq_mul, mul_assoc]⟩
    · refine ((w584159 (w464246 _ (w032966 (w279451 u))).differentiableAt (im _ (w032966 (w279451 u))) (φ (w221971 z))).and
        (nhdsWithin_le_nhds (w113056.mem_nhds (v379739 (w279451 u))))).mono fun w v h => v.1 ?_
      rw [← (e w v.2).2, w541884.inj _ h, (e z (v379739 (w279451 u))).2]
    · have w508236 := w621237.trans hb
      obtain ⟨L₁, l1, w079641, w166225, w285968, w924829⟩ := w615762.v537254 w299695.w933413.w196227 w299695.w933413.w354946 w299695.w933413.w638166 w375114 w007793 (w633428 w484959 (w693945.v381367 le_rfl))
        le_rfl (κ := w825663 D.L ℂ) (le_trans B w508236) ((w566685.trans w106687).trans w508236) (w408590.mono (w106687.trans w508236) subset_rfl)
        (fun i => (w412269 i).mono (w106687.trans w508236) subset_rfl fun _ _ => rfl) (w615762.w658740 w457948 (w512847.trans hb))
        (w707052 K p (fun z u => (e z u).1) fr w408590 hψ (((w693945.ad B (w693945.ad B (w693945.w220534 B (by decide)) (w693945.v381367 w106687)) (w693945.v381367 w826752)).trans w512847).trans hb))
        (w581521.L.w084195 D.mem) fun i k => ((v921748.w130823 (u := fun z => ψ (y z)) (w614768 i k) fun t => v921748.v850030 ⟨ι t, fun z u => hψ z u t⟩).mono
          ((mul_one b).trans_le (w826752.trans w508236))).congr fun z u => congrFun₂ (hΓ _ (e z (v379739 u)).1) i k
      obtain ⟨L', w456038, w475049, w303567, w824431⟩ := w486391 H (le_trans B w508236) (w253057.trans w508236) w079641 w166225 (P := fun t => w964983.v930430 D δ⁻¹ * (G (y (z t)) * S₁))
        (y := fun t => v089970 δ⁻¹ (y (z t))) (fun i j => w927711 (w284301 (P := fun _ => w964983.v930430 D δ⁻¹) (fun _ _ => w729416 0 _)
          (w284301 w924829 (Q := fun _ => S₁) fun _ _ => w729416 0 _) i j) (by omega)) fun t =>
        ⟨by rw [Matrix.mul_assoc, Matrix.mul_assoc, (fl _ (w279451 (w007793.w279451 t))).1], (w681394 (w125775 _ (w007793.w279451 t)) (fl _ (w279451 (w007793.w279451 t)))).v159054
          (w964983.P.w611667 w109143).1 ((w964983.P.w611667 w109143).2.2 _ (w125775 _ (w007793.w279451 t)))⟩
      exact ⟨L', fun u m => w456038 u (l1 u m), w475049, w303567, fun i => w927711 (w789916 w456038 (w285968 _)) (w693945.w743159 (by decide)), w824431⟩
  · obtain ⟨z, hz, rfl⟩ := w360776 u
    have w965372 : z ∈ w720778 a := fun j => ⟨(hz j).1, lt_of_lt_of_le (by norm_num) (hz j).2⟩
    obtain ⟨x, hx, w733626, tr⟩ := hn z fun j => ⟨(hz j).1.le, (hz j).2⟩
    have := w557745 D _ a N (w833493 g (w693945.v381367 w826752)) (w482854 w110838 (w693945.w743159 (by decide))) w603763 (fun j => (z j).im) (fun j => (hz j).2) x hx w733626 _ tr
    rw [w693945.w400815] at this
    exact ⟨y z, (e z (v379739 (w279451 w965372))).1, ⟨z, w965372, rfl⟩, this, (e z (v379739 (w279451 w965372))).2⟩

theorem w667821 {C} (cl : w056596 C) (ce : ∀ 𝔉, w823596 D θ Z 𝔉 → C 𝔉 c₀) (w321856 : w310941 ζ R (Set.univ : Set (V r)) (w388782 ζ b)) :
    ∃ 𝔉 : _ → Prop, (∀ γ ∈ D.w499190 M, C (fun x => 𝔉 (v089970 γ x)) (R * c₀)) ∧
      ∀ x ∈ O, ∃ γ ∈ D.w499190 M, 𝔉 (v089970 γ x) ∧ w987681 (A 8 (F^[2] R)) (v089970 γ x) := by
  obtain ⟨N, hN, a, φ, c, w321856⟩ := w321856
  have : ∀ i, ∃ 𝔉 : _ → Prop, (∀ γ ∈ D.w499190 M, C (fun x => 𝔉 (v089970 γ x)) c₀) ∧
      ∀ x ∈ w231743 (a i), φ i x ∈ ψ '' O → ∃ w ∈ O, 𝔉 w ∧ w987681 (A 8 (F^[2] R)) w ∧ ψ w = φ i x := fun i => by
    by_cases h : ∃ x ∈ w231743 (a i), φ i x ∈ ψ '' O
    · obtain ⟨x, u, w, v, e⟩ := h
      have u' : x ∈ w544874 1000 (a i) := w952040 (by norm_num) u
      exact (v382616 H ho w942977 w384715 un no w557745 w375114 M0 w654583 bs o g l w512847 ac fr (c i).1 fun x' u'' => ac.im w v _ fun Q z => e ▸ ((c i).2 Q z).elim
        (fun k => iff_of_true (k x u') (k x' u'')) fun k => iff_of_false (k x u') (k x' u'')).imp fun _ k =>
          ⟨fun γ m => ce _ (k.1 γ m), fun x u _ => k.2 x u⟩
    · exact ⟨fun _ => False, fun _ _ => cl.up _ _ _ _ (cl.un Empty (fun _ _ => False) c₀ 1 (·.elim) (by simp)) (fun _ => False.elim)
        (one_mul _).le, fun x u v => (h ⟨x, u, v⟩).elim⟩
  choose 𝔉 h h' using this
  refine ⟨fun x => ∃ i, 𝔉 i x, fun γ m => cl.un _ _ _ _ (fun i => h i γ m) ((Fintype.card_fin N).trans_le hN), fun x u => ?_⟩
  obtain ⟨i, z, v, e⟩ := w321856 (ψ x) trivial
  obtain ⟨w, u', k, k', e'⟩ := h' i z v ⟨x, u, e.symm⟩
  obtain ⟨ι, t⟩ := ac.w456816
  obtain ⟨c, c0, d⟩ := t x u
  obtain ⟨c', w090228, d'⟩ := t w u'
  obtain ⟨γ, hγ, rfl⟩ := (bs.sep x (ac.op.2 x u).1 w (ac.op.2 w u').1).1 ⟨c' / c, div_ne_zero w090228 c0, funext fun j => by
    rw [Pi.smul_apply, d, d', e', e, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ c0]⟩
  exact ⟨γ, hγ, ⟨i, k⟩, k'⟩
end

theorem v738330 (ce : w550986) (sg : w820545) (al : w013798 D M θ ζ b) {C} (cc : w056596 C) (w512847 : v023688 (w733626 F) b ≤ Z) (hc : ∀ 𝔉, w823596 D θ Z 𝔉 → C 𝔉 c₀) :
    C (w583508 D b) (Z * (Z * (Z * c₀))) := by
  classical
  obtain ⟨𝒪, n, w321856, h⟩ := al
  have B := g.w942729.1
  have l : b ≤ F^[115 * b] b := w844177 o (j := 0) (Nat.zero_le _) b
  have L : A 12 (F^[2] (F^[115 * b] b)) ≤ v023688 (w733626 F) b := by
    have w583709 : b + b ≤ w733626 F b := ((w693945.ad B (w693945.v381367 le_rfl) (w693945.v381367 le_rfl)).trans (o.w779923.le b)).trans (w844177 o (j := 1) (k := 99) (by decide) b)
    have w747348 : 1 ≤ b := le_trans (by decide) B
    have a2 : ∀ x, A 12 x ≤ F^[2] x := fun x =>
      (w693945.w743159 (k := 9 + 9) (by decide)).trans (w693945.w400815.ge.trans ((o.w779923.le _).trans (o.w779923.mono (o.w779923.le x))))
    refine (a2 _).trans ?_
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, w399838.v023688]
    generalize w733626 F b = t at w583709
    rw [w733626, ← Function.iterate_mul]
    exact w844177 o (by omega) b
  have cl : ∀ r ≤ b, w310941 ζ (F^[115 * b] b) (Set.univ : Set (V r)) (w388782 ζ b) := fun r k =>
    (ce s ζ F b r o B k).mono (w844177 o (Nat.mul_le_mul_left _ k) b) subset_rfl
  generalize F^[115 * b] b = R at l L cl
  replace L := L.trans w512847
  have : ∀ O : 𝒪, ∃ 𝔉 : _ → Prop, (∀ γ ∈ D.w499190 M, C (fun x => 𝔉 (v089970 γ x)) (R * c₀)) ∧
      ∀ x ∈ O.1, ∃ γ ∈ D.w499190 M, 𝔉 (v089970 γ x) ∧ w987681 (A 8 (F^[2] R)) (v089970 γ x) := fun O =>
    let ⟨r, _, _, _, _, _, _, ac, fr⟩ := h O.1 O.2
    w667821 H ho w942977 w384715 un no w557745 w375114 M0 w654583 bs o g l ((w693945.w743159 (by decide)).trans L) ac fr cc hc (cl r ac.op.1)
  choose 𝔉 k k' using this
  have w106687 : R ≤ F^[2] R := w844177 o (j := 0) zero_le_two R
  generalize F^[2] R = S at L k' w106687
  have w826752 : b ≤ A 8 S := w693945.v381367 (l.trans w106687)
  have w455145 : w524132 (A 8 S) := le_trans B w826752
  have w533896 := g.w942729.2.1.trans w826752
  obtain ⟨Γ, w979360, G2⟩ := w463310.w414867 D.n (w060607.w857491^[10] (A 2 (A 8 S)))
  have w752123 : Γ.card ≤ Z := (w979360.trans (w541884.w130284 ((w693945.v381367 w533896).trans (w060607.w180749 10 _)))).trans ((Function.iterate_add_apply w060607.w857491 2 10 _).ge.trans
    ((w060607.w461592 (w455145.trans (w693945.v381367 le_rfl)) (by decide)).trans ((w693945.w400815.trans w693945.w400815).le.trans ((w693945.w743159 (by decide)).trans L))))
  have w199456 : R ≤ Z := (w693945.v381367 w106687).trans L
  refine cc.up _ _ _ _ (cc.un (Γ.filter (· ∈ D.w499190 M)) (fun γ x => ∃ O, 𝔉 O (v089970 γ.1 x)) _ Z (fun γ => cc.un _ _ _ Z
    (fun O => k O _ (Finset.mem_filter.1 γ.2).2) ((Fintype.card_coe 𝒪).trans_le (n.trans (l.trans w199456))))
      ((Fintype.card_coe _).trans_le ((Γ.card_filter_le _).trans w752123))) (fun x ⟨P, p1, p2⟩ => ?_) (by gcongr)
  obtain ⟨O, v, w⟩ := w321856 x p2.1
  obtain ⟨γ, hγ, p, p'⟩ := k' ⟨O, v⟩ x w
  exact ⟨⟨γ, Finset.mem_filter.2 ⟨(G2 γ).2 (w541884.small sg w455145 w533896 (w410405 p1 w826752) (((w581521.L.w229411 D M).1 _).1 hγ).1 (w361972 p2
    (one_div_le_one_div_of_le (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) B)) (Nat.cast_le.2 w826752))) p'), hγ⟩⟩, _, p⟩
end
end w837530.C
