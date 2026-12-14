import P.M80636
import P.M39928
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w725121
open Matrix w581521.L w581521.w926680 w581521.w964983.P w581521.w569026.w708367 w810138.w250134 MvPolynomial
open W (w137743 w093127 w039537 v699051 w748115 w921278 w213904 w739545 w467740 w409063 w225675 w997872 v426578 Int v658437 v413262 w134706)
open w964983 (v930430 v376252 w731612)
open W.w249835 (w579332)

theorem w272396 {O 𝓕 V : Type} [CommRing O] [IsDomain O] [Algebra ℂ O] [CommRing 𝓕] [Algebra ℂ 𝓕] [AddCommGroup V] [Module ℂ V]
    {E : ℕ → Submodule ℂ O} (o : 1 ∈ E 0) (mul : ∀ {a b x y}, x ∈ E a → y ∈ E b → x * y ∈ E (a + b)) (ρ : O →ₐ[ℂ] 𝓕) (Φ : V →ₗ[ℂ] 𝓕)
    {k Q : ℕ} [Module.Finite ℂ (E k)] (w345994 : ∀ j ≤ 3 * Q + k, ∀ g ∈ E j, ρ g = 0 → g = 0) {S : Set V}
    (w733344 : ∀ x ∈ Submodule.span ℂ S, ∃ u ∈ E k, ∃ w ≤ Q, ∃ v ∈ E w, v ≠ 0 ∧ ρ v * (ρ u - Φ x) = 0)
    (w592866 : ∀ u ∈ E k, ∃ x ∈ Submodule.span ℂ S, Φ x = ρ u) : ∃ b : Module.Basis (Fin (Module.finrank ℂ (E k))) ℂ (E k),
      ∃ w ≤ Module.finrank ℂ (E k) * Q, ∃ v ∈ E w, v ≠ 0 ∧ ∀ i, ∃ x ∈ S, ρ v * (ρ (b i) - Φ x) = 0 := by
  let G := fun x (u : E k) => ∃ w ≤ Q, ∃ v ∈ E w, v ≠ 0 ∧ ρ v * (ρ u - Φ x) = 0
  have a : ∀ x ∈ Submodule.span ℂ S, ∃ u ∈ Submodule.span ℂ {u | ∃ x ∈ S, G x u}, G x u := fun x h => by
    induction h using Submodule.span_induction with
    | mem x m =>
      obtain ⟨u, p, q⟩ := w733344 x (Submodule.subset_span m)
      exact ⟨⟨u, p⟩, Submodule.subset_span ⟨x, m, q⟩, q⟩
    | zero => exact ⟨0, zero_mem _, 0, Q.zero_le, 1, o, one_ne_zero, by simp⟩
    | smul c x _ p =>
      obtain ⟨u, p, w, l, v, m, n, e⟩ := p
      exact ⟨c • u, Submodule.smul_mem _ _ p, w, l, v, m, n, by
        rw [SetLike.val_smul, map_smul, map_smul, ← smul_sub, mul_smul_comm, e, smul_zero]⟩
    | add x y s t p q =>
      obtain ⟨⟨u, p, w, l, v, m, n, e⟩, u', p', w', l', v', m', n', e'⟩ := p, q
      obtain ⟨u₃, p₃, w₃, l₃, v₃, m₃, n₃, e₃⟩ := w733344 _ (add_mem s t)
      obtain rfl := sub_eq_zero.1 ((mul_eq_zero.1 (w345994 _ (by omega) _ (mul (mul (mul m m') m₃) (sub_mem p₃ (u + u').2)) (by
        simp only [map_mul, map_sub, map_add, AddMemClass.coe_add] at e₃ ⊢
        linear_combination ρ v * ρ v' * e₃ - ρ v' * ρ v₃ * e - ρ v * ρ v₃ * e'))).resolve_left (mul_ne_zero (mul_ne_zero n n') n₃))
      exact ⟨u + u', add_mem p p', w₃, l₃, v₃, m₃, n₃, e₃⟩
  have t : ⊤ ≤ Submodule.span ℂ {u | ∃ x ∈ S, G x u} := fun u _ => by
    obtain ⟨x, m, e⟩ := w592866 u u.2
    obtain ⟨u', p, w, l, v, q, n, e'⟩ := a x m
    rwa [← show u' = u from Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 (w345994 _ (by omega) _ (mul q (sub_mem u'.2 u.2)) (by
      rwa [map_mul, map_sub, ← e]))).resolve_left n))]
  let b := (Module.Basis.ofSpan t).reindex ((Module.Basis.ofSpan t).indexEquiv (Module.finBasis ℂ (E k)))
  choose x x1 w l v m n e using fun i => Module.Basis.ofSpan_subset t ⟨_, (Module.Basis.reindex_apply _ _ i).symm.trans (rfl : _ = b i)⟩
  refine ⟨b, ∑ i, w i, (Finset.sum_le_card_nsmul _ _ Q fun i _ => l i).trans_eq (by simp), ∏ i, v i, ?_,
    Finset.prod_ne_zero_iff.2 fun i _ => n i, fun i => ⟨x i, x1 i, ?_⟩⟩
  · exact Finset.cons_induction (motive := fun s => ∏ i ∈ s, v i ∈ E (∑ i ∈ s, w i)) o
      (fun i s _ h => by rw [Finset.prod_cons, Finset.sum_cons]; exact mul (m i) h) _
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, mul_assoc, e, mul_zero]
theorem w659326 {ι : Type} [Fintype ι] {B : ℝ} {f : ι → ℂ} (h : ∀ i, w134706 B (f i)) : w134706 (Fintype.card ι + B) (∑ i, f i) := by
  simpa using w581521.W.w249835.v957874 Finset.univ 1 f (fun i _ => h i) (B' := Fintype.card ι) (by
    simpa using (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
theorem w742221 {B : ℝ} {x y : ℂ} (a : w134706 B x) (b : w134706 B y) : w134706 (2 + B) (x - y) := by
  simpa [sub_eq_add_neg] using w659326 (f := ![x, -y]) fun i => by
    fin_cases i; exacts [a, by simpa using w581521.W.w249835.w524161 b 1]
variable {D : w063846} {Γ : Subgroup (w473129 D.n)} {γ : w473129 D.n} {l : w427199 D.n ℚ} {k : ℕ} {f : w295602 D.n ℝ → ℂ} {y : w295602 D.n ℝ}
theorem w121865 (c : v783488.w122178 D) (h : γ ∈ D.w499190 3) (m : v974137 D (w277309 γ * l * w277309 γ⁻¹) f) : v974137 D l fun y => f (v089970 γ y) := by
  obtain ⟨a, C, j, b⟩ := m
  obtain ⟨K, K0, q⟩ := (LinearMap.toContinuousLinearMap (γ.1.map (Int.cast : ℤ → ℝ)).mulVecLin).bound
  refine ⟨(w733708 c).2 ((((w733708 c).1 a).comp (c.w499379 γ (v905798 h)).differentiableOn fun v x =>
    (c.bij.2 _ (w893910 (v905798 h) (c.bij.1 v x).1)).1).congr fun v x =>
      congrArg f (c.bij.2 _ (w893910 (v905798 h) (c.bij.1 v x).1)).2.1.symm), |C| * (1 + K) ^ j, j, fun y x => (b _ (w003778 h x)).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by
    nlinarith [norm_nonneg y, show ‖v089970 γ y‖ ≤ K * ‖y‖ from q y]) j) (by positivity) (abs_nonneg C)
theorem w792373 {m : ℕ} {φ : w295602 D.n ℝ → Fin m → ℂ} (h : ∀ j, w380327 D Γ l k (φ · j)) (x : Fin m → ℂ) : w380327 D Γ l k fun y => x ⬝ᵥ φ y :=
  ⟨Finset.sum_fn Finset.univ (fun j => x j • fun y => φ y j) ▸ Finset.sum_induction _ (v974137 D l) (fun _ _ => w598235) w221065
    fun j _ => w690656 (h j).1 _, fun γ g e y a => by
      beta_reduce
      rw [show φ (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k • φ y from funext fun j => (h j).2 γ g e y a, dotProduct_smul]; rfl⟩
theorem w984706 (cn : w731612) (δ : w473129 D.n) (h : γ ∈ D.w499190 3) (m : y ∈ D.X) :
    D.w825404 (v930430 D (δ * γ)) y = D.w825404 (v930430 D δ) (v089970 γ y) * D.w825404 (v930430 D γ) y := by rw [w099627, (w733844 cn (v905798 h) m).2.1]

theorem w606759 (cn : w731612) (w130284 : v783488.w832119) (w924829 : F.w311857) (w557745 : w943397) (w845117 : w711017) (w345994 : w176990) (w733344 : w635875) : w056619 := fun η w512593 D₀ y₀ t₀ C n => by
  classical
  obtain ⟨⟨c₀, _, -, h0⟩, c₂, h2⟩ := w557745 D₀ y₀ t₀ C n, w845117 D₀ C.w996675.1 n
  obtain ⟨⟨c₃, _, -, h3⟩, c₁, _, -, h1⟩ := w345994 D₀ y₀ t₀ C n, w733344 η w512593 D₀ y₀ t₀ C n
  obtain ⟨a₁, p1⟩ : w497977 fun W => (W + 3 * W ^ c₁) ^ c₃ + W ^ c₂ * W * W ^ n * W ^ c₁ := by pb
  obtain ⟨a₂, p2⟩ : w497977 fun W => 2 * (2 * W) ^ c₀ * W := by pb
  obtain ⟨a₃, w042049⟩ : w497977 fun W => W ^ a₂ + (W ^ a₂ * (2 + 5 * W + W ^ a₂) + 2 * W) := by pb
  beta_reduce at p1 p2 w042049
  refine ⟨a₁ + c₁ + a₃ + 1, (), trivial, fun D ι X t s hn b E Γ Y B k β F L hB w564077 hF => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = X + Y + k + 2 := ⟨_, rfl⟩
  rw [← hS] at hB ⊢
  have w649985 : 2 ≤ S := by omega
  have q0 : ∀ c ≤ a₁ + c₁ + a₃ + 1, S ^ c ≤ B := fun c v => (Nat.pow_le_pow_right (by omega) v).trans hB
  have w676976 : S ≤ B := by simpa using q0 1 (by omega)
  have w087246 := (p1 S w649985).trans (Nat.pow_le_pow_right (by omega) (show a₁ ≤ a₁ + c₁ + a₃ + 1 by omega))
  obtain ⟨c, -⟩ := w130284 D
  haveI := v202846 (w403806 w924829 D)
  obtain ⟨𝓛, l1, o⟩ := h0 D ι X t s hn b E Γ Y B L
  generalize hT : B ^ (a₁ + c₁ + a₃ + 1) = T at hF
  have T1 : B ^ c₁ ≤ T := hT ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have w074002 : B ≤ T := hT ▸ Nat.le_self_pow (by omega) B
  choose m φ m1 w066881 using fun i l => show ∃ (m : ℕ) (φ : w295602 D.n ℝ → Fin m → ℂ), m ≤ β ∧ (w925012 D B (t i) l → _) from
    (em (w925012 D B (t i) l)).elim (fun h => (hF.2 i l h).imp fun _ a => a.imp fun _ a => ⟨a.1, fun _ => a.2⟩)
      fun h => ⟨0, 0, by simpa using w564077, fun a => (h a).elim⟩
  let R := fun l => Classical.epsilon fun l' => l' ∈ 𝓛 ∧ ∃ γ ∈ Γ, w277309 γ * l * w277309 γ⁻¹ = l'
  have w391106 : ∀ (γ δ : w473129 D.n) l, w277309 γ * (w277309 δ * l * w277309 δ⁻¹) * w277309 γ⁻¹ = w277309 (γ * δ) * l * w277309 (γ * δ)⁻¹ := fun γ δ l => by
    simp only [_root_.mul_inv_rev, w418333, mul_assoc]
  have w588463 : ∀ l, ∀ δ ∈ Γ, R (w277309 δ * l * w277309 δ⁻¹) = R l := fun l δ d => congrArg Classical.epsilon (_root_.funext fun l' => propext (and_congr_right'
    ⟨fun ⟨γ, g, e⟩ => ⟨_, mul_mem g d, w391106 γ δ l ▸ e⟩, fun ⟨γ, g, e⟩ => ⟨_, mul_mem g (inv_mem d), by rwa [w391106, inv_mul_cancel_right]⟩⟩))
  choose! w678882 g g1 g2 using fun i l (h : w925012 D B (t i) l) => show R l ∈ 𝓛 ∧ ∃ γ ∈ Γ, w277309 γ * l * w277309 γ⁻¹ = R l from
    Classical.epsilon_spec (p := fun l' => l' ∈ 𝓛 ∧ ∃ γ ∈ Γ, w277309 γ * l * w277309 γ⁻¹ = l') ((o i l h).2.1.elim fun γ a => ⟨_, a.2, γ, a.1, rfl⟩)
  have w355143 : ∀ i l, w925012 D B (t i) l → w925012 D B (t i) (R l) := fun i l h => g2 i l h ▸ (o i l h).2.2 _ (g1 i l h)
  have w886707 : ∀ i l, w925012 D B (t i) l → ∀ y ∈ w409063 D (w093127 l), v089970 (g i l) y ∈ w409063 D (w093127 (R l)) := fun i l h y x =>
    g2 i l h ▸ w003778 (L.1 (g1 i l h)) x
  let κ := Σ p : Fin 2 × 𝓛, Fin (m p.1 p.2)
  let J := fun i l y => D.w825404 (v930430 D (g i l)⁻¹) (v089970 (g i l) y) ^ k
  have w585370 : ∀ i l, w925012 D B (t i) l → ∀ y ∈ D.X, J i l y * D.w825404 (v930430 D (g i l)) y ^ k = 1 := fun i l h y x => by
    rw [← mul_pow, ← w984706 cn _ (L.1 (g1 i l h)) x, inv_mul_cancel, show v930430 D 1 = 1 from w533388, w827375 cn x, one_pow]
  let a := fun i l y (q : κ) => if q.1.1 = i ∧ q.1.2 = R l then φ _ _ (v089970 (g i l) y) q.2 * J i l y else 0
  have w273546 : ∀ (x : κ → ℂ) i l h y (p : 𝓛), p = R l → a i l y ⬝ᵥ x = (fun j => x ⟨(i, p), j⟩) ⬝ᵥ φ i p (v089970 (g i l) y) * J i l y :=
    fun x i l (h : w925012 D B (t i) l) y p e => by
      rw [dotProduct, Fintype.sum_sigma, Finset.sum_eq_single (i, p) (fun q _ n => Finset.sum_eq_zero fun j _ => by
        simp only [a]; rw [if_neg fun z => n (Prod.ext z.1 (Subtype.ext (z.2.trans e.symm))), zero_mul]) (by simp), dotProduct,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp only [a]; rw [if_pos ⟨trivial, e⟩]; ring
  have w942729 : ∀ i l y, w925012 D B (t i) l → w039537 l y = y → w467740 D T y → ∃ σ : ℂ, σ ≠ 0 ∧ w134706 (β + β) (σ * F i l y) ∧
      ∀ q, w134706 (β + β) (σ * a i l y q) := fun i l y h e x => by
    obtain ⟨n, ⟨-, σ, s0, s1⟩, -⟩ := (w066881 i _ (w355143 i l h)).2 _ (w886707 i l h y ⟨x.1.1, e⟩).2 (w507632 (L.1 (g1 i l h)) x)
    obtain ⟨-, τ, t0, t1⟩ := ((w066881 i l h).2 y e x).2.2 _ (g1 i l h)
    have j := w585370 i l h y x.1.1
    rw [g2 i l h] at t1
    refine ⟨_, mul_ne_zero (mul_ne_zero (mul_ne_zero s0 t0) n) (right_ne_zero_of_mul_eq_one j), ?_, ?_⟩
    · convert w581521.W.w249835.mul (s1 none) (t1 1) using 1
      simp only [Option.elim, Matrix.cons_val]; ring
    rintro ⟨⟨i', l', v⟩, q⟩
    simp only [a]
    split_ifs with z
    · obtain ⟨rfl, rfl⟩ := z
      convert w581521.W.w249835.mul (s1 (some q)) (t1 0) using 1
      simp only [Option.elim, Matrix.cons_val]
      linear_combination σ * τ * F i' (R l) (v089970 (g i' l) y) * φ i' (R l) (v089970 (g i' l) y) q * j
    · rw [mul_zero]; exact w581521.W.w249835.v665726
  choose σ s0 s1 using fun p : {p : (Fin 2 → w427199 D.n ℚ) × w295602 D.n ℝ // (∀ i, w925012 D B (t i) (p.1 i)) ∧ w783655 D (w039537 ι y₀) t η T p.1 p.2} =>
    show ∃ σ : ℂ, σ ≠ 0 ∧ ∀ q, w134706 (2 + 5 * β) ((σ • (a 0 (p.1.1 0) p.1.2 - a 1 (p.1.1 1) p.1.2)) q) by
      obtain ⟨⟨l, x⟩, u, v⟩ := p
      choose σ s0 s1 s2 using fun i => w942729 i (l i) x (u i) (v.2.1 i) v.1
      obtain ⟨-, τ, t0, t1⟩ := hF.1 l x u v
      have n := fun i => mul_ne_zero (s0 i) ((w066881 i _ (u i)).2 x (v.2.1 i) v.1).1
      refine ⟨_, mul_ne_zero (mul_ne_zero (n 0) (n 1)) t0, fun q => ?_⟩
      convert w742221 (w581521.W.w249835.mul (w581521.W.w249835.mul (s2 0 q) (s1 1)) (t1 0)) (w581521.W.w249835.mul (w581521.W.w249835.mul (s2 1 q) (s1 0)) (t1 1)) using 1
      · ring
      · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hz := w579332 _ κ _ _ (Fintype.card κ) (by positivity) s1 ((Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℂ))
  obtain ⟨_, d⟩ := w219665 L.1 fun j f => h2 D ι X Γ Y k j f s hn b L
  have key := fun w733344 => w272396 (E := w732858 D Γ) (fun _ _ _ _ _ => by simp) w268223 (w723876 D t B)
    (of fun p : w779333 D t B => a p.1.1 p.1.2.1 p.1.2.2).mulVecLin (k := k) (Q := S ^ c₁) (fun j l g m z => by
      obtain ⟨g, a, rfl⟩ := w008896 L.1 m
      exact Subtype.ext (funext fun y => h3 D ι X t s hn b E Γ Y j B g L ((Nat.pow_le_pow_left (by omega) _).trans
        ((Nat.le_add_right _ _).trans (w087246.trans hB))) a (fun l y u v x => congrFun z ⟨(0, l, y), u, x.1.1, v⟩) y y.2))
    w733344 fun u hu => by
      obtain ⟨u, u1, rfl⟩ := w008896 L.1 hu
      choose! x hx using fun (p : Fin 2 × 𝓛) h => (w066881 p.1 p.2 h).1.2 u ⟨w695950 u1.1 _, fun γ g _ y m => w492203 u1 g m.1⟩
      have e : ∀ i l, w925012 D B (t i) l → ∀ y ∈ w409063 D (w093127 l), a i l y ⬝ᵥ (fun q => x q.1 q.2) = u y := fun i l h y m => by
        rw [w273546 _ i l h y ⟨_, w678882 i l h⟩ rfl, ← hx (i, ⟨_, w678882 i l h⟩) (w355143 i l h) _ (w886707 i l h y m), w492203 u1 (g1 i l h) m.1]
        linear_combination u y * w585370 i l h y m.1
      exact ⟨_, hz _ fun p => by rw [smul_dotProduct, sub_dotProduct, e _ _ (p.2.1 0) _ ⟨p.2.2.1.1.1, p.2.2.2.1 0⟩,
        e _ _ (p.2.1 1) _ ⟨p.2.2.1.1.1, p.2.2.2.1 1⟩, sub_self, smul_zero], funext fun p => e _ _ p.2.1 _ p.2.2⟩
  refine (key fun x hx => ?_).elim fun bs ⟨w, w247127, v, v1, v2, v3⟩ => ?_
  swap
  · obtain ⟨z, w617143, w020316, w209388⟩ := w569348 L.1 bs
    obtain ⟨v, w490815, rfl⟩ := w008896 L.1 v1
    refine ⟨_, z, w, v, w020316, w617143, w247127.trans ((Nat.mul_le_mul_right _ (d.trans (Nat.mul_le_mul (by gcongr <;> omega)
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (w221502.trans hn)))))).trans
        ((Nat.le_add_left _ _).trans w087246)), ⟨w490815, by_contra fun z => v2 (Subtype.ext (funext fun y => by_contra fun n => z ⟨y, y.2, n⟩))⟩,
      fun l y h e x v0 => ?_⟩
    obtain ⟨τ, t0, t1, t2⟩ := w942729 0 l y h e (w871686 x w074002)
    obtain ⟨W, hW⟩ : ∃ W, W = B + ⌊β⌋₊ + 2 := ⟨_, rfl⟩
    have w747348 : β ≤ W := by rw [hW]; push_cast; linarith [Nat.lt_floor_add_one β, B.cast_nonneg (α := ℝ)]
    have w583709 : Fintype.card κ ≤ W ^ a₂ := le_trans (by
      rw [Fintype.card_sigma]
      refine (Finset.sum_le_card_nsmul _ _ W fun p _ => by rw [Fintype.card_fin]; exact mod_cast (m1 _ _).trans w747348).trans ?_
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, smul_eq_mul]
      gcongr
      exact l1.trans (Nat.pow_le_pow_left (by omega) _)) (p2 W (by omega))
    have w462446 : Fintype.card κ + (Fintype.card κ * (2 + 5 * β + Fintype.card κ) + (β + β)) ≤ (B + β + 2) ^ (a₁ + c₁ + a₃ + 1) := by
      have w493100 : (Fintype.card κ : ℝ) ≤ W ^ a₂ := by exact mod_cast w583709
      have w810668 : ((W : ℝ) ^ a₂ + (W ^ a₂ * (2 + 5 * W + W ^ a₂) + 2 * W)) ≤ W ^ (a₁ + c₁ + a₃ + 1) := by
        exact mod_cast (w042049 W (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega))
      refine le_trans (by rw [← two_mul]; gcongr) (w810668.trans (pow_le_pow_left₀ W.cast_nonneg ?_ _))
      rw [hW]; push_cast; linarith [Nat.floor_le w564077]
    refine ⟨fun z => ((w066881 0 l h).2 y e (w871686 x w074002)).1 (congrFun z none), τ, t0, fun o => w581521.W.w249835.mono ?_ w462446⟩
    rcases o with _ | i
    · exact w581521.W.w249835.mono t1 (by rw [← add_assoc]; exact le_add_of_nonneg_left (by positivity))
    obtain ⟨u, u1, w780697⟩ := v3 i
    have := sub_eq_zero.1 ((mul_eq_zero.1 (congrFun w780697 ⟨(0, l, y), h, x.1.1, e⟩)).resolve_left v0)
    convert w659326 fun q => w581521.W.w249835.mul (u1.2 q) (t2 q) using 1
    change τ * z y i = _
    rw [(w209388 i ⟨y, x.1.1⟩).trans this]
    exact (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun q _ => by simp only [of_apply]; ring)
  clear key hz s1 w942729 h0 h2 h3 p1 p2 w042049 w087246 hF w557745 w845117 w345994 w733344 w924829 w130284 l1 d hT w074002 m1 hB
  refine (h1 D ι X t s hn b E Γ Y B L k (fun i l y => a i l y ⬝ᵥ x) (hS ▸ q0 _ (by omega))
    (w504318 ⟨fun i l h y m => ⟨?_, fun δ d => ?_⟩, fun l y u v => ?_⟩ T1)).elim
    fun u ⟨w, v, u1, w247127, ⟨v1, y, w223984, y2⟩, w780697⟩ => ⟨mk u1, w242872 u1, w, hS ▸ w247127, mk v1, w242872 v1, fun z => y2 (congrArg (w473680 ⟨y, w223984⟩) z), funext fun p =>
      mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => sub_eq_zero.2 (w780697 _ _ p.2.1 _ p.2.2 n))⟩
  · beta_reduce
    rw [funext fun y => w273546 x i l h y ⟨_, w678882 i l h⟩ rfl]
    obtain ⟨w630743, C, j, w367541⟩ := (w902096 D).pow_mem (w006277 cn (v930430 D (g i l)⁻¹)) k
    exact w121865 c (L.1 (g1 i l h)) ((congrArg (w926680.v974137 D · _) (g2 i l h)).mpr (w671595 (w792373 (w066881 i _ (w355143 i l h)).1.1 _).1
      ⟨w630743, C, j, fun y m => w367541 y m.1⟩))
  · have h' := (o i l h).2.2 δ d
    have e := (w792373 (w066881 i _ (w355143 i l h)).1.1 fun j => x ⟨(i, ⟨_, w678882 i l h⟩), j⟩).2 _ (mul_mem (mul_mem (g1 i _ h') d)
      (inv_mem (g1 i l h))) (by
        have := w391106 (g i (w277309 δ * l * w277309 δ⁻¹) * δ * (g i l)⁻¹) (g i l) l
        rw [inv_mul_cancel_right, ← w391106 _ δ, g2 i _ h', g2 i l h, w588463 l δ d] at this
        generalize g i _ * δ * (g i l)⁻¹ = ε at this ⊢
        rw [← congrArg (· * w277309 ε) this, mul_assoc _ (w277309 ε⁻¹), (w745033 ε).2, mul_one]) _ (w886707 i l h y m)
    have w630743 := w984706 cn (g i (w277309 δ * l * w277309 δ⁻¹) * δ * (g i l)⁻¹) (L.1 (g1 i l h)) m.1
    rw [inv_mul_cancel_right, w984706 cn _ (L.1 d) m.1] at w630743
    have w367541 := congrArg (· ^ k) w630743
    simp only [mul_pow, ← w964983.P.w963817, inv_mul_cancel_right] at w367541 e
    beta_reduce
    rw [w273546 x i l h y ⟨_, w678882 i l h⟩ rfl, w273546 x i _ h' _ ⟨_, w678882 i l h⟩ (w588463 l δ d).symm, ← w964983.P.w963817, e]
    have w030712 := w585370 i l h y m.1
    have w437510 := w585370 i _ h' _ (w893910 (v905798 (L.1 d)) m.1)
    generalize J i l y = A, J i _ (v089970 δ y) = A', _ ⬝ᵥ φ i _ (v089970 (g i l) y) = G at w030712 w437510 ⊢
    linear_combination G * (D.w825404 (v930430 D δ) y ^ k * A * w437510 - A * A' * w367541 -
      D.w825404 (v930430 D (g i (w277309 δ * l * w277309 δ⁻¹) * δ * (g i l)⁻¹)) (v089970 (g i l) y) ^ k * A' * w030712)
  · have := (Submodule.span_le (p := LinearMap.ker (dotProductBilin ℂ ℂ _))).2 (fun _ h => h.1 ⟨(l, y), u, v⟩) hx
    rw [LinearMap.mem_ker, dotProductBilin_apply_apply, smul_dotProduct, sub_dotProduct] at this
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (s0 _))
end w581521.w569026.w725121
