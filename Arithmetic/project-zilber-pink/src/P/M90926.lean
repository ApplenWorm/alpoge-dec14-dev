import P.M68664
import P.M70462
import P.M89270
import P.M97688
import P.M64802
import P.M03807
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w725121.H
open Matrix w581521.L w581521.w926680 w581521.w964983.P w581521.w569026.w708367 w810138.w250134 MvPolynomial
open W (w137743 w093127 w039537 v699051 w748115 w921278 w213904 w739545 w467740 w409063 w225675 w997872 v426578 Int v658437 v413262 w134706)
open w964983 (v930430 v376252 w731612)
open w643685.P (w579332)
variable {D : w063846} {Γ : Subgroup (w473129 D.n)} {γ : w473129 D.n} {l : w427199 D.n ℚ} {k : ℕ} {f : w295602 D.n ℝ → ℂ} {y : w295602 D.n ℝ}
theorem w978478 (c₀ c₁ c₂ c₃ n m : ℕ) (h : c₀ + c₁ + c₂ + c₃ + n = m) : ∃ a₁ a₂ a₃, a₁ + c₁ + a₃ + 1 ≤ (m + 9) * (m + 9) ∧
    (∀ W, 2 ≤ W → (W + 3 * W ^ c₁) ^ c₃ + W ^ c₂ * W * W ^ n * W ^ c₁ ≤ W ^ a₁) ∧ (∀ W, 2 ≤ W → 2 * (2 * W) ^ c₀ * W ≤ W ^ a₂) ∧
    ∀ W, 2 ≤ W → W ^ a₂ + (W ^ a₂ * (2 + 5 * W + W ^ a₂) + 2 * W) ≤ W ^ a₃ := by
  have ad : ∀ {W x y i j : ℕ}, 2 ≤ W → x ≤ W ^ i → y ≤ W ^ j → x + y ≤ W ^ (i + j + 1) := fun {W x y i j} w a b => by
    have u := a.trans (Nat.pow_le_pow_right (by omega) (i.le_add_right j))
    have v := b.trans (Nat.pow_le_pow_right (by omega) (j.le_add_left i))
    have := Nat.mul_le_mul_left (W ^ (i + j)) w
    rw [pow_succ]; omega
  have mu : ∀ {W x y i j : ℕ}, x ≤ W ^ i → y ≤ W ^ j → x * y ≤ W ^ (i + j) := fun a b => (Nat.mul_le_mul a b).trans_eq (pow_add _ _ _).symm
  have w613781 : ∀ {W x i c : ℕ}, x ≤ W ^ i → x ^ c ≤ W ^ (i * c) := fun a => (Nat.pow_le_pow_left a _).trans_eq (pow_mul _ _ _).symm
  have co : ∀ {W c : ℕ}, 2 ≤ W → c ≤ W ^ c := fun w => (Nat.lt_pow_self w).le
  have o : ∀ W : ℕ, W ≤ W ^ 1 := fun W => (pow_one W).ge
  refine ⟨_, _, _, ?_, fun W w => ad w (w613781 (ad w (o W) (mu (co w) le_rfl))) (mu (mu (mu le_rfl (o W)) le_rfl) le_rfl),
    fun W w => mu (mu (co w) (w613781 (mu (co w) (o W)))) (o W),
    fun W w => ad w le_rfl (ad w (mu le_rfl (ad w (ad w (co w) (mu (co w) (o W))) le_rfl)) (mu (co w) (o W)))⟩
  nlinarith [Nat.mul_le_mul (show c₁ ≤ m by omega) (show c₃ ≤ m by omega)]
theorem w245842 (cn : w731612) (w130284 : v783488.w832119) (w924829 : F.w311857) (w557745 : w056091) (w845117 : w902960) (w345994 : w416958) (w733344 : w729009) : w581521.w643685.w060332 := fun η w512593 D₀ y₀ t₀ C n => by
  classical
  obtain ⟨⟨c₀, _, -, h0⟩, c₂, h2⟩ := w557745 D₀ y₀ t₀ C n, w845117 D₀ C.w996675.1 n
  obtain ⟨⟨c₃, _, -, h3⟩, c₁, _, -, h1⟩ := w345994 D₀ y₀ t₀ C n, w733344 η w512593 D₀ y₀ t₀ C n
  obtain ⟨a₁, a₂, a₃, p0, p1, p2, w042049⟩ := w978478 c₀ c₁ c₂ c₃ n _ rfl
  have b₀ : w399838.w930260.w588642 ((w399838.w930260.w065886 D₀ y₀ t₀).v873474 ((w399838.w930260.w943200 n).v873474 (w399838.w930260.w856118 η)))
    (w399838.w930260.w943200 ((c₀ + c₁ + c₂ + c₃ + n + 9) * (c₀ + c₁ + c₂ + c₃ + n + 9))) (w399838.w930260.v836415 80) := inferInstance
  refine .intro (a₁ + c₁ + a₃ + 1) (b := ⟨fun R s => Nat.le_trans p0 (b₀.le R s)⟩)
    ⟨(), trivial, fun D ι X t s hn b E Γ Y B k β F L hB w564077 hF => ?_⟩
  clear p0 b₀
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
    · convert w643685.P.mul (s1 none) (t1 1) using 1
      simp only [Option.elim, Matrix.cons_val]; ring
    rintro ⟨⟨i', l', v⟩, q⟩
    simp only [a]
    split_ifs with z
    · obtain ⟨rfl, rfl⟩ := z
      convert w643685.P.mul (s1 (some q)) (t1 0) using 1
      simp only [Option.elim, Matrix.cons_val]
      linear_combination σ * τ * F i' (R l) (v089970 (g i' l) y) * φ i' (R l) (v089970 (g i' l) y) q * j
    · rw [mul_zero]; exact w643685.P.v665726
  choose σ s0 s1 using fun p : {p : (Fin 2 → w427199 D.n ℚ) × w295602 D.n ℝ // (∀ i, w925012 D B (t i) (p.1 i)) ∧ w783655 D (w039537 ι y₀) t η T p.1 p.2} =>
    show ∃ σ : ℂ, σ ≠ 0 ∧ ∀ q, w134706 (2 + 5 * β) ((σ • (a 0 (p.1.1 0) p.1.2 - a 1 (p.1.1 1) p.1.2)) q) by
      obtain ⟨⟨l, x⟩, u, v⟩ := p
      choose σ s0 s1 s2 using fun i => w942729 i (l i) x (u i) (v.2.1 i) v.1
      obtain ⟨-, τ, t0, t1⟩ := hF.1 l x u v
      have n := fun i => mul_ne_zero (s0 i) ((w066881 i _ (u i)).2 x (v.2.1 i) v.1).1
      refine ⟨_, mul_ne_zero (mul_ne_zero (n 0) (n 1)) t0, fun q => ?_⟩
      convert w742221 (w643685.P.mul (w643685.P.mul (s2 0 q) (s1 1)) (t1 0)) (w643685.P.mul (w643685.P.mul (s2 1 q) (s1 0)) (t1 1)) using 1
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
    refine ⟨fun z => ((w066881 0 l h).2 y e (w871686 x w074002)).1 (congrFun z none), τ, t0, fun o => w643685.P.mono ?_ w462446⟩
    rcases o with _ | i
    · exact w643685.P.mono t1 (by rw [← add_assoc]; exact le_add_of_nonneg_left (by positivity))
    obtain ⟨u, u1, w780697⟩ := v3 i
    have := sub_eq_zero.1 ((mul_eq_zero.1 (congrFun w780697 ⟨(0, l, y), h, x.1.1, e⟩)).resolve_left v0)
    convert w659326 fun q => w643685.P.mul (u1.2 q) (t2 q) using 1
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
end w581521.w569026.w725121.H
