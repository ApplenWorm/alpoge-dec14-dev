import P.M95536
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w725121
open Matrix w581521.L w581521.w926680 w581521.w964983.P w581521.w569026.w708367 w810138.w250134 MvPolynomial
open W (w137743 w093127 w039537 v699051 w748115 w921278 w213904 w739545 w467740 w409063 w225675 w997872 v426578 Int v658437 v413262 w134706)
open w964983 (v930430 v376252 w731612)
variable {D : w063846} {Γ : Subgroup (w473129 D.n)} {k : ℕ}

theorem w022064 {κ : Type} {R : Polynomial (MvPolynomial κ ℂ)} (m : R.Monic) {w : ℕ} (w579066 : 0 < w) {x : κ → ℂ} {P : MvPolynomial κ ℂ} {t : ℂ}
    (h : (R.scaleRoots (P ^ w)).eval₂ (eval x) (t ^ w) = 0) :
    ‖t‖ ≤ (R.natDegree + 1) * (1 + ∑ i ∈ Finset.range R.natDegree, ‖eval x (R.coeff i)‖) * ‖eval x P‖ := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.natDegree_scaleRoots, Finset.sum_range_succ_comm,
    Polynomial.coeff_scaleRoots_natDegree, m.leadingCoeff, map_one, one_mul] at h
  have s0 : 0 ≤ ∑ i ∈ Finset.range R.natDegree, ‖eval x (R.coeff i)‖ := by positivity
  have := W.w941637.v485831 _ id _ _ ((1 + ∑ i ∈ Finset.range R.natDegree, ‖eval x (R.coeff i)‖) * ‖eval x P‖ ^ w) _ (by positivity)
    (fun i => Finset.mem_range.1) (fun i hi => by
      rw [Polynomial.coeff_scaleRoots, map_mul, map_pow, map_pow, norm_mul, norm_pow, norm_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (((Finset.single_le_sum (f := fun i => ‖eval x (R.coeff i)‖) (fun _ _ => norm_nonneg _) hi).trans
        (le_add_of_nonneg_left zero_le_one)).trans (le_self_pow₀ (by linarith) (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi))))
        (by positivity)) h
  rw [norm_pow, Finset.card_range, ← mul_assoc] at this
  refine le_of_pow_le_pow_left₀ w579066.ne' (by positivity) (this.trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by simp) (by linarith)) w579066.ne') (by positivity)
theorem w779923 {ι : Type} (s : Finset ι) {a : ι → w295602 D.n ℝ → ℂ} (h : ∀ i, a i ∈ D.w414667) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ D.X, 1 + ∑ i ∈ s, ‖a i y‖ ≤ C * (1 + ‖y‖) ^ j := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, 0, by simp⟩
  | cons i s n ih =>
    obtain ⟨⟨C, j, p⟩, -, C', j', q⟩ := ih, h i
    have k : ∀ (C : ℝ) (y : w295602 D.n ℝ) {i}, i ≤ j + j' → C * (1 + ‖y‖) ^ i ≤ |C| * (1 + ‖y‖) ^ (j + j') := fun C y i l =>
      mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (v207317 y) l) (by positivity) (abs_nonneg C)
    exact ⟨|C| + |C'|, j + j', fun y m => by
      rw [Finset.sum_cons, add_mul]
      linarith [p y m, q y m, k C y (Nat.le_add_right j j'), k C' y (Nat.le_add_left j' j)]⟩
theorem w972899 (w833144 : w624149) (cn : w731612) (c : v783488.w122178 D) (ir : D.w346320 D.X) (L : Γ ≤ D.w499190 3) {κ : Type} {s : w295602 D.n ℝ → κ → ℂ}
    (hs : ∀ i, (s · i) ∈ D.w414667) {R : Polynomial (MvPolynomial κ ℂ)} (m : R.Monic) {w a : ℕ} (w579066 : 0 < w) {P : MvPolynomial κ ℂ}
    {φ p : w295602 D.n ℝ → ℂ} (f : w380327 D Γ 1 (k + a) φ) (q : w380327 D Γ 1 a p) (e : ∀ y ∈ D.X, p y = eval (s y) P) (p0 : ¬ ∀ y ∈ D.X, p y = 0)
    (h : ∀ y ∈ D.X, (R.scaleRoots (P ^ w)).eval₂ (eval (s y)) (φ y ^ w) = 0) : ∃ u, w380327 D Γ 1 k u ∧ ∀ y ∈ D.X, φ y = u y * p y := by
  have cm := fun i => w047497 (w902096 D) hs (R.coeff i)
  obtain ⟨C, j, b⟩ := w779923 (Finset.range R.natDegree) cm
  rw [w484330] at f q
  obtain ⟨ψ, a1, a2⟩ := w833144 _ c.Ω _ _ c.op.1 c.op.2.1.isPreconnected ((w733708 c).1 f.1.1) ((w733708 c).1 q.1.1)
    (by_contra fun z => p0 fun y m => by_contra fun n => z ⟨_, (c.bij.2 y m).1, by rwa [(c.bij.2 y m).2.1]⟩) fun v w573381 => by
      have := (c.w464246.1 v w573381).continuousAt
      have t : ContinuousAt (fun v => C * (1 + ‖c.pt v‖) ^ j) v := by fun_prop
      refine ⟨(R.natDegree + 1) * (C * (1 + ‖c.pt v‖) ^ j + 1), ?_⟩
      filter_upwards [t.eventually (gt_mem_nhds (lt_add_one _)), c.op.1.mem_nhds w573381] with x x1 w838305
      have w862646 := (c.bij.1 x w838305).1
      rw [e _ w862646]
      exact (w022064 m w579066 (h _ w862646)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((b _ w862646).trans x1.le)
        (by positivity)) (norm_nonneg _))
  obtain ⟨u, u1, w780697⟩ : ∃ u, D.w750543 u ∧ ∀ y ∈ D.X, φ y = u y * p y := ⟨fun y => ψ (c.cd y), (w733708 c).2 (a1.congr fun v w573381 =>
    congrArg ψ (c.bij.1 v w573381).2), fun y m => by simpa only [(c.bij.2 y m).2.1] using a2 _ (c.bij.2 y m).1⟩
  have hp : ∀ n, D.w750543 (u ^ n) := fun n => n.rec (one_mem (w902096 D)).1 fun n i => w081034 i u1
  have w991243 : u ∈ D.w414667 := ⟨u1, (R.natDegree + 1) * C, j, fun y x => by
    have := (ir p _ q.1.1 (w854739 (fun i => w081034 (cm i).1 (hp (w * i))) (Finset.range (R.natDegree + 1))) fun y x => by
      have := h y x
      rw [w780697 y x, mul_pow, mul_comm, e y x, ← map_pow, Polynomial.scaleRoots_eval₂_mul, map_pow, ← e y x,
        Polynomial.eval₂_eq_sum_range] at this
      simp only [Pi.mul_apply, Pi.pow_apply, pow_mul]
      exact mul_eq_zero.2 ((mul_eq_zero.1 this).imp_left fun z => eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero z))).resolve_left p0 y x
    have := w022064 (P := 1) (t := u y) (x := s y) m w579066 (by
      rw [one_pow, Polynomial.scaleRoots_one, Polynomial.eval₂_eq_sum_range]
      simpa only [Pi.mul_apply, Pi.pow_apply, pow_mul] using this)
    rw [map_one, norm_one, mul_one] at this
    exact this.trans (mul_assoc _ C _ ▸ mul_le_mul_of_nonneg_left (b y x) (by positivity))⟩
  refine ⟨u, w484330.2 ⟨w991243, fun γ g y x => sub_eq_zero.1 ((ir p _ q.1.1 ((w902096 D).sub_mem (w736802 c (v905798 (L g)) w991243)
    ((w902096 D).mul_mem ((w902096 D).pow_mem (w006277 cn (v930430 D γ)) k) w991243)).1 fun y x => ?_).resolve_left p0 y x)⟩, w780697⟩
  have := f.2 γ g y x
  rw [w780697 y x, w780697 _ (w893910 (v905798 (L g)) x), q.2 γ g y x] at this
  refine mul_left_cancel₀ (pow_ne_zero a (w733844 cn (v905798 (L g)) x).1) ?_
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  linear_combination this
section
variable (D Γ) (y₀ : w295602 D.n ℝ) (t : Fin 2 → w427199 D.n ℚ) (η : ℝ) (B T : ℕ)
abbrev w779333 := {p : Fin 2 × w427199 D.n ℚ × w295602 D.n ℝ // w925012 D B (t p.1) p.2.1 ∧ p.2.2 ∈ w409063 D (w093127 p.2.1)}
def w072722 (f : w417289 D) : w779333 D t B → ℂ := fun p => f p.1.1 p.1.2.1 p.1.2.2
def w723876 : w321541 D →ₐ[ℂ] w779333 D t B → ℂ := Pi.algHom ℂ _ fun p => w473680 ⟨_, p.2.2.1⟩
def w355979 (k : ℕ) : Submodule ℂ (w779333 D t B → ℂ) where
  carrier := w072722 D t B '' {f | w457959 D y₀ t η Γ B T k f}
  add_mem' := by
    rintro _ _ ⟨f, a, rfl⟩ ⟨g, b, rfl⟩
    exact ⟨f + g, ⟨fun i l m y x => ⟨w598235 (a.1 i l m y x).1 (b.1 i l m y x).1, fun γ h => (congrArg₂ (· + ·)
      ((a.1 i l m y x).2 γ h) ((b.1 i l m y x).2 γ h)).trans (mul_add _ _ _).symm⟩, fun l x p q =>
        congrArg₂ (· + ·) (a.2 l x p q) (b.2 l x p q)⟩, rfl⟩
  zero_mem' := ⟨0, ⟨fun _ _ _ _ _ => ⟨w221065, fun _ _ => (mul_zero _).symm⟩, fun _ _ _ _ => rfl⟩, rfl⟩
  smul_mem' := by
    rintro c _ ⟨f, a, rfl⟩
    exact ⟨c • f, ⟨fun i l m y x => ⟨w690656 (a.1 i l m y x).1 c, fun γ h => (congrArg (c * ·)
      ((a.1 i l m y x).2 γ h)).trans (mul_left_comm _ _ _)⟩, fun l x p q => congrArg (c * ·) (a.2 l x p q)⟩, rfl⟩
variable {D Γ y₀ t η B T}
theorem w180353 {a b : ℕ} {x y : w779333 D t B → ℂ} (p : x ∈ w355979 D Γ y₀ t η B T a) (q : y ∈ w355979 D Γ y₀ t η B T b) :
    x * y ∈ w355979 D Γ y₀ t η B T (a + b) := by
  obtain ⟨⟨f, a, rfl⟩, g, b, rfl⟩ := p, q
  exact ⟨f * g, ⟨fun i l m y x => ⟨w671595 (a.1 i l m y x).1 (b.1 i l m y x).1, fun γ h => (congrArg₂ (· * ·)
    ((a.1 i l m y x).2 γ h) ((b.1 i l m y x).2 γ h)).trans (by rw [pow_add]; exact mul_mul_mul_comm _ _ _ _)⟩, fun l x p q =>
      congrArg₂ (· * ·) (a.2 l x p q) (b.2 l x p q)⟩, rfl⟩
theorem w520953 (L : Γ ≤ D.w499190 3) {x : w321541 D} (p : x ∈ w732858 D Γ k) : w723876 D t B x ∈ w355979 D Γ y₀ t η B T k := by
  obtain ⟨f, a, rfl⟩ := w008896 L p
  exact ⟨fun _ _ => f, ⟨fun _ l _ _ x => ⟨w695950 a.1 l, fun γ h => w492203 a h x.1⟩, fun _ _ _ _ => rfl⟩, rfl⟩
theorem w301759 {f : w417289 D} (h : w457959 D y₀ t η Γ B T k f) {i l} (m : w925012 D B (t i) l) (n : (w409063 D (w093127 l)).Nonempty) : w380327 D Γ l k (f i l) :=
  ⟨(h.1 i l m _ n.choose_spec).1, fun γ g e y x => by
    have := (h.1 i l m y x).2 γ g
    rwa [e, mul_assoc, (w745033 γ).1, mul_one] at this⟩
end

theorem v569708 (cn : w731612) (w130284 : v783488.w832119) (w924829 : F.w311857) (w557745 : w943397) (w701320 : w412839) (fs : w219593) (w845117 : w711017) (w345994 : w176990) (low : w864901) (w152945 : w811203)
    (w833144 : w624149) : w635875 := fun η w512593 D₀ y₀ t₀ C n => by
  obtain ⟨c₀, _, -, h0⟩ := w557745 D₀ y₀ t₀ C n
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := w701320 n, w845117 D₀ C.w996675.1 n
  obtain ⟨⟨c₃, _, -, h3⟩, ⟨c₄, _, -, h4⟩, w319233, _, -, h5⟩ := w345994 D₀ y₀ t₀ C n, low D₀ y₀ t₀ C n, w152945 η w512593 D₀ y₀ t₀ C n
  obtain ⟨a₁, p1⟩ : w497977 fun W => n.factorial * (W ^ c₂ * W) * (5 * (W + 3) ^ c₁ * W ^ (c₄ + w319233)) ^ n + 1 := by pb
  obtain ⟨a₂, p2⟩ : w497977 fun W => (W + 3) ^ c₁ * (n.factorial * (W ^ c₂ * W) * (2 * (W + 3) ^ c₁) ^ n * W ^ a₁) := by pb
  obtain ⟨a₃, w042049⟩ : w497977 fun W => w477336 ((W + 3) ^ c₁) (W ^ (c₄ + w319233)) (W ^ a₁) (W * W ^ a₂) +
    (W ^ a₂ + 1) * w477336 ((W + 3) ^ c₁) (W ^ (c₄ + w319233)) (W ^ a₁) W := by unfold w477336; pb
  obtain ⟨a₄, w182631⟩ : w497977 fun W => (W + 2 * W ^ a₃) ^ (c₃ + w319233 + 1) := by pb
  beta_reduce at p1 p2 w042049 w182631
  refine ⟨a₄ + w319233, (), trivial, fun D ι X t s hn b E Γ Y B L k f hB hf => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = X + Y + k + 2 := ⟨_, rfl⟩
  rw [← hS] at hB ⊢
  have w649985 : 2 ≤ S := by omega
  have w087246 := (w182631 S w649985).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a₄ w319233))
  have w105579 : ∀ x c, x ≤ S + 2 * S ^ a₃ → c ≤ c₃ + w319233 + 1 → x ^ c ≤ B := fun x c u v =>
    (Nat.pow_le_pow_left u c).trans ((Nat.pow_le_pow_right (by omega) v).trans (w087246.trans hB))
  obtain ⟨c, -⟩ := w130284 D
  have ir := w403806 w924829 D
  haveI := v202846 ir
  obtain ⟨w, r, w579066, w247127, z, w617143, w020316⟩ := h1 D X hn s b.2.2.2.2.1 3 three_pos dvd_rfl
  replace w247127 : w ≤ (S + 3) ^ c₁ := w247127.trans (Nat.pow_le_pow_left (by omega) _)
  have G : ∃ (σ : w295602 D.n ℝ → Fin (v426578 D + 1) → ℂ) (h : ∀ i, w380327 D Γ 1 w (σ · i)), w161820 (w732858 D Γ) (fun i => mk (h i)) w (S ^ c₂ * S) := by
    obtain ⟨A, a1, a2⟩ := fs D 3 w r z three_pos dvd_rfl w579066 w617143 w020316
    refine ⟨fun x => A *ᵥ z x, fun i => w484330.2 ⟨w473002 Finset.univ fun j => (w902096 D).smul_mem (w617143 j).1 (A i j), fun γ q y m => ?_⟩,
      w113447 L.1 w579066 _ a1 (fun k f => a2 Γ Y k f L) fun k j f u v => (h2 D ι X Γ Y k j f s hn b L u v).trans (by gcongr <;> omega)⟩
    beta_reduce
    rw [show z (v089970 γ y) = D.w825404 (v930430 D γ) y ^ w • z y from funext fun j => (w617143 j).2 γ (L.1 q) y m, mulVec_smul]; rfl
  obtain ⟨e, he⟩ := w568974 s
  have en := he ▸ w221502.trans hn
  rw [he] at G
  obtain ⟨σ, hσ, G⟩ := G
  have w450000 : ∀ x c, x ≤ S → c ≤ c₄ + w319233 → x ^ c ≤ w * S ^ (c₄ + w319233) := fun x c u v =>
    (Nat.pow_le_pow_left u c).trans ((Nat.pow_le_pow_right (by omega) v).trans (Nat.le_mul_of_pos_left _ w579066))
  obtain ⟨u₀, ⟨u1, y₁, w223984, y2⟩, -, w991243⟩ := h4 D ι X t s hn b E B _ (w450000 _ _ (by omega) (by omega))
  replace u1 : w380327 D Γ 1 _ u₀ := ⟨u1.1, fun γ g => u1.2 γ (L.1 g)⟩
  obtain ⟨𝓛, -, o⟩ := h0 D ι X t s hn b E Γ Y B L
  have H : w387038 (w732858 D Γ) (w355979 D Γ (w039537 ι y₀) t η B (B ^ (a₄ + w319233))) (w723876 D t B) (mk u1) (w * S ^ (c₄ + w319233)) (S ^ a₃) := {
    mul := w180353
    res := w520953 L.1
    mem := ⟨w242872 u1, fun z => y2 (congrArg (w473680 ⟨y₁, w223984⟩) z)⟩
    w345994 := fun j l g m z => by
      obtain ⟨g, a, rfl⟩ := w008896 L.1 m
      exact Subtype.ext (funext fun y => h3 D ι X t s hn b E Γ Y j B g L (w105579 _ _ (by omega) (by omega)) a
        (fun l y u v x => congrFun z ⟨(0, l, y), u, x.1.1, v⟩) y y.2)
    w152945 := fun j l g m i => by
      haveI := (G.dim (w * S ^ (c₄ + w319233) + (w * S ^ (c₄ + w319233) + j))).1
      obtain ⟨z, w617143, -⟩ := w569348 L.1 (Module.finBasis ℂ (w732858 D Γ (w * S ^ (c₄ + w319233) + (w * S ^ (c₄ + w319233) + j))))
      choose g' g1 g2 using m
      have w236842 : ∀ x, ∃ (C : ℝ) (g'' : w417289 D), C ≠ 0 ∧ (w457959 D (w039537 ι y₀) t η Γ B (B ^ w319233) _ g'' ∧ w334057 D t B _ g'' 1) ∧
          w072722 D t B g'' = (C : ℂ) • (w723876 D t B (mk u1) * g x) := fun x => by
        choose! C hC using fun (p : Fin 2 × 𝓛) (m : w925012 D B (t p.1) p.2) =>
          (w991243 Γ Y j _ 0 _ _ L m (w301759 (g1 x) m (o _ _ m).1)).1
        obtain ⟨C', hC'⟩ := (Set.finite_range C).bddAbove
        have w420966 := w920373 (g1 x) u1
        have C0 : 0 < |C'| + 1 := by positivity
        refine ⟨(|C'| + 1)⁻¹, _, (inv_pos.2 C0).ne', ⟨w504318 (w119955 w420966 w263818 ((|C'| + 1)⁻¹ : ℝ))
          (Nat.pow_le_pow_right (w105579 1 0 (by omega) (by omega)) (by omega)), fun i l m y a => ?_⟩, by
            rw [← g2]; simp only [sub_zero]; rfl⟩
        obtain ⟨-, ⟨γ, v1, v2⟩, v3⟩ := o i l m
        rw [w499866, sub_zero, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 C0).le, inv_mul_le_iff₀ C0,
          ← w191001 cn (L.1 v1) a.1 ((w420966.1 i l m y a).2 γ v1)]
        linarith [hC (i, ⟨_, v2⟩) (v3 γ v1) _ (w003778 (L.1 v1) a), hC' ⟨(i, ⟨_, v2⟩), rfl⟩, le_abs_self C']
      choose C g'' w747348 w583709 w462446 using w236842
      obtain ⟨a, a0, a1⟩ := h5 D ι X t s hn b E Γ Y B L _ _ _ z g'' (by have := w450000 1 0 (by omega) (by omega); omega)
        (w450000 _ _ (by omega) (by omega)) (w105579 _ _ (by omega) (by omega)) w617143 w583709
      refine a0 (funext fun x => (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 i (fun x => a x * C x) (funext fun p => ?_)
        x)).resolve_right (Complex.ofReal_ne_zero.2 (w747348 x)))
      simp only [mul_smul, ← w462446, Finset.sum_apply]
      exact a1 _ _ p.2.1 _ p.2.2 }
  have f1 : ∀ x y, 1 ≤ y → x ≤ y → x ^ (e + 1) ≤ y ^ n := fun x y u v => (Nat.pow_le_pow_left v _).trans (Nat.pow_le_pow_right u en)
  obtain ⟨K, P, φ, R, r1, r2, w080042, w773159, w126696, w884570, w597132⟩ := w241745 G H (by positivity) (a := S ^ a₁) (lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.factorial_le (by omega))) (f1 _ _ (Nat.succ_le_of_lt (by positivity)) (by gcongr))) (p1 S w649985))
    ⟨f, hf, rfl⟩ rfl (le_trans (by
      have := (Nat.mul_le_mul w247127 (Nat.mul_le_mul_right (S ^ a₁) (Nat.mul_le_mul (Nat.mul_le_mul_right (S ^ c₂ * S)
        (Nat.factorial_le en)) (f1 (2 * w) _ (Nat.succ_le_of_lt (by positivity)) (Nat.mul_le_mul_left 2 w247127))))).trans (p2 S w649985)
      have : k ≤ S := by omega
      unfold w477336
      generalize w * (_ * S ^ a₁) = N at *
      gcongr) (w042049 S w649985))
  obtain ⟨φ, f2, rfl⟩ := w008896 L.1 w773159
  obtain ⟨p, w207706, w694113⟩ := w008896 L.1 (G.ev r2)
  have p0 : mk w207706 ≠ 0 := fun z => w080042 (G.ind _ _ r2 (w694113.trans z))
  obtain ⟨u, w816711, w033666⟩ := w972899 w833144 cn c ir L.1 (fun i => (w484330.1 (hσ i)).1) w884570 w579066 f2 w207706
    (fun y m => (congrArg (w473680 ⟨y, m⟩) w694113).symm.trans (RingHom.congr_fun (w908342 hσ ⟨y, m⟩) P))
    (fun z => p0 (Subtype.ext (funext fun y => z y y.2))) fun y m => by
      have := congrArg (w473680 ⟨y, m⟩).toRingHom w597132
      rwa [Polynomial.hom_eval₂, w908342, map_zero, map_pow] at this
  obtain ⟨v, w337210, w574061⟩ := w008896 L.1 (G.mul H.mem.1 (w242872 w207706))
  refine ⟨u, _, v, w816711, r1.trans ((show _ ≤ S + 2 * S ^ a₃ by omega).trans ((Nat.le_self_pow (by omega) _).trans w087246)),
    ⟨w337210, by_contra fun z => mul_ne_zero H.mem.2 p0 (w574061.trans (Subtype.ext (funext fun y => by_contra fun n => z ⟨y, y.2, n⟩)))⟩,
    fun i l m y a v0 => mul_left_cancel₀ v0 ?_⟩
  have w727708 : u₀ y * p y = v y := congrArg (w473680 ⟨y, a.1⟩) w574061
  have w586233 : u₀ y * (p y * f i l y - φ y) = 0 := congrFun (w694113 ▸ w126696) ⟨(i, l, y), m, a⟩
  rw [← w727708]
  linear_combination -w586233 - u₀ y * w033666 y a.1
end w581521.w569026.w725121
