import P.M78849
import P.M75365

set_option autoImplicit false
noncomputable section
namespace w581521.v405338
open Matrix Set w581521.v568754 w581521.w234091 w581521.w234091.w544874
open w810138 (w478944)
open w810138.F (w047238)
open w581521.w964983 (v930430 w488775)
variable {D : w063846} {Γ : Subgroup (w473129 D.n)} {ι : Type} [Fintype ι] {u : w295602 D.n ℝ → ι → ℂ} {k : ℕ}

theorem w869583 {K d} {x : ι → ℂ} (h : w773707 K d x) (e : ℕ) : (d + 2) ^ e ≤ (d + 1) ^ (2 * e) := by
  obtain ⟨Q, a, b⟩ := h
  obtain ⟨w, c, -⟩ := b (RingEquiv.refl ℂ) fun _ _ => rfl
  have := (Finset.card_pos.2 ⟨w, c⟩).trans_le a
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) e
theorem w283938 {K d} {x y : ι → ℂ} (h : w773707 K d x) (h' : w773707 K d y) : w773707 K (d * d) fun p : ι × ι => x p.1 * y p.2 := by
  classical
  obtain ⟨Q, a, b⟩ := h
  obtain ⟨R, a', b'⟩ := h'
  refine ⟨(Q ×ˢ R).image fun w p => w.1 p.1 * w.2 p.2, Finset.card_image_le.trans ((Finset.card_product _ _).le.trans
    (Nat.mul_le_mul a a')), fun σ f => ?_⟩
  obtain ⟨_, c, s, s0, rfl⟩ := b σ f
  obtain ⟨_, c', t, t0, rfl⟩ := b' σ f
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product c c'), s * t, mul_ne_zero s0 t0, funext fun p => by
    simp [mul_mul_mul_comm]⟩
variable (v : w579524)
include v
omit [Fintype ι] in
theorem w803672 {E : w063846} {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : w028215 e) {Δ} (g : w478217 e Γ Γ Δ) (c : w963519 D Γ k u) :
    w963519 E Δ k (w228768 e u u) := by
  refine ⟨fun p => ⟨mul_mem (show _ ∈ w457948 E from w397338 h v.ch (c.w457948 p.1).1) (w971959 h v.ch (c.w457948 p.2).1),
    fun γ m z a => ?_⟩, fun z a o => ?_, fun z a z' a' ⟨s, s0, o⟩ => ?_⟩ <;> obtain ⟨x, y, rfl⟩ := w133794 e z <;>
    obtain ⟨a, b⟩ := (w719340 h x y).1 a
  · obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    simp only [w055416, w771944, v930430, w957479, w649772 h v.ch a b]
    exact (congrArg₂ _ ((c.w457948 p.1).2 α i x a) ((c.w457948 p.2).2 β j y b)).trans (by rw [mul_pow, mul_mul_mul_comm]; rfl)
  · obtain ⟨i, p⟩ := Function.ne_iff.1 (c.ne x a)
    obtain ⟨j, q⟩ := Function.ne_iff.1 (c.ne y b)
    exact mul_ne_zero p q ((w771944 u u (i, j)).symm.trans (congrFun o _))
  · obtain ⟨x', y', rfl⟩ := w133794 e z'
    obtain ⟨a', b'⟩ := (w719340 h x' y').1 a'
    have o : ∀ i j, u x' i * u y' j = s * (u x i * u y j) := fun i j => by simpa only [w771944, Pi.smul_apply, smul_eq_mul] using congrFun o (i, j)
    obtain ⟨i₀, p⟩ := Function.ne_iff.1 (c.ne x' a')
    obtain ⟨j₀, q⟩ := Function.ne_iff.1 (c.ne y' b')
    obtain ⟨α, i, _, rfl, rfl⟩ := c.sep x a x' a' (w096910 (c.ne x a) (c.ne x' a') fun i j => mul_right_cancel₀ q (by
      linear_combination u x i * o j j₀ - u x j * o i j₀))
    obtain ⟨β, j, _, rfl, rfl⟩ := c.sep y b y' b' (w096910 (c.ne y b) (c.ne y' b') fun i j => mul_right_cancel₀ p (by
      linear_combination u y i * o i₀ j - u y j * o i₀ i))
    exact ⟨_, (g _).2 ⟨α, i, β, j, rfl⟩, _, rfl, (w055416 _ _ _ _).symm⟩
theorem v939934 (w962180 : w876214) (ms : w167898) (w341874 : w447751) {S : w911996} (w040329 : w650551 S) (ar : v724242 D.L D.y₀ Γ) (c : w963519 D Γ k u)
    (s : Finset ℂ) : ∃ e : ℕ, ∀ d, ∀ x ∈ D.X, ∀ φ, w800474 D.L D.L (D.v804134 x) φ → w343542 φ *ᵥ x ∈ D.X → w773707 s d (u x) →
      w773707 s d (u (w343542 φ *ᵥ x)) → ∃ N : ℕ, 0 < N ∧ N ≤ (d + 2) ^ e ∧ ∀ a, w684624 a ∈ D.v804134 x → ∃ b, (N : ℚ) • φ *ᵥ w684624 a = w684624 b := by
  obtain ⟨E, e, h⟩ := v592540 D D
  obtain ⟨Δ, g, b⟩ := w255969 h v ar ar
  obtain ⟨m, ga⟩ := w670872 v w962180 b (w803672 v h g c) ms w040329 s
  obtain ⟨l, w341874⟩ := w341874 D D E e h
  obtain ⟨r, hr⟩ := w475849.v024928 (((Polynomial.X * Polynomial.X + 2) ^ m + 2) ^ l)
  refine ⟨r, fun d x i φ p j q q' => ?_⟩
  have z := (w719340 h _ _).2 ⟨i, j⟩
  obtain ⟨γ, o, t⟩ := ga (d * d) _ z ((funext (w771944 u u)).symm ▸ w283938 q q')
  rw [w270377 v (w648609 v.lv (b.1 γ o)) z] at t
  obtain ⟨α, -, β, -, rfl⟩ := (g γ).1 o
  have w456038 : E.v804134 (w426023 e x (w343542 φ *ᵥ x)) ≤ (D.v804134 x).map ((w900012 ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := w731507 ⟨z, by
    rintro _ ⟨a, w, rfl⟩ _ ⟨a', w', rfl⟩
    exact ⟨_, (L.w958473 i).2.1 a w a' w', (congrArg (w426023 e _) (p a w a' w')).trans (w936440 h _ _ _ _).symm⟩,
    L.w990276.2 fun ψ => ⟨_, L.w990276.1 (L.w958473 i).2.2 ψ, (congrArg (w426023 e _) (L.w717446 ψ φ x).symm).trans (w308360 ψ).symm⟩⟩
  have w475049 : ∀ a b, w430843 (v908891 e α β) *ᵥ w426023 e a b = w426023 e (w430843 α *ᵥ a) (w430843 β *ᵥ b) := fun a b => by rw [w430843, w957479, w150287]; rfl
  have w303567 : ∀ (γ : w473129 D.n) a, w430843 γ⁻¹ *ᵥ w430843 γ *ᵥ a = a := fun γ a => by
    rw [mulVec_mulVec, show w430843 γ⁻¹ * w430843 γ = 1 from (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans (by
      rw [Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]), one_mulVec]
  have w824431 : ∀ b, v780494 e 0 b ∈ (E.v804134 (w426023 e x (w343542 φ *ᵥ x))).map (w430843 (v908891 e α β)).mulVecLin → b = 0 := fun b ⟨w, w247127, w187560⟩ => by
    obtain ⟨a, -, rfl⟩ := w456038 w247127
    obtain ⟨w223984, y2⟩ := (w584070 _ _ _ _).1 ((w475049 a (φ *ᵥ a)).symm.trans w187560)
    rw [← y2, ← w303567 α a, w223984, mulVec_zero, mulVec_zero, mulVec_zero]
  obtain ⟨N, n0, n1, w570428⟩ := w341874 _ _ t fun b w _ => w824431 b w
  refine ⟨N, n0, n1.trans (by simpa using hr d), fun a w => ?_⟩
  obtain ⟨y, w223984⟩ := w079738.1 (w731507 (w546915 h (L.w958473 z)) w)
  obtain ⟨a', -, y2⟩ := w456038 w223984
  obtain ⟨rfl, rfl⟩ : a' = w684624 a ∧ φ *ᵥ a' = y := (w584070 _ _ _ _).1 y2
  obtain ⟨f, w501625⟩ := w570428 (α.1 *ᵥ a) (w430843 β *ᵥ φ *ᵥ w684624 a) ⟨_, w223984, (w475049 _ _).trans (congrArg (w426023 e · _) (v286093.w680328 _ a).symm)⟩
    fun b w => by simp [w824431 b w, v027078]
  exact ⟨β⁻¹.1 *ᵥ f, by rw [v286093.w680328, ← w501625, mulVec_smul]; exact congrArg _ (w303567 β _).symm⟩

theorem w622782 (w685942 : w262357) (g : Γ ≤ D.w499190 1) (c : w067722 D.L D.y₀ Γ) : ∃ u : w295602 D.n ℝ → Fin c.r → ℂ, w963519 D Γ c.k u ∧
    ∀ s d y, c.w943908 s d y ↔ y ∈ D.X ∧ w047238 (Subfield.closure (s : Set ℂ)) d (u y) := by
  obtain ⟨B, d1, d2, d3⟩ := w685942 D
  refine ⟨fun y i => c.f i (B y), ⟨fun i => let ⟨a, b, t⟩ := (d3 Γ g _).1 _ (c.form i); ⟨w807794 v.nu a t, b⟩,
    fun y m z => (c.ne y _ (d1 y m)).elim fun i w => w (congrFun z i), fun x m y m' ⟨s, _, e⟩ =>
      (c.sep x _ y _ (d1 x m) (d1 y m') fun i j => ?_).imp fun _ t => ⟨t.1, x, rfl, t.2⟩⟩, fun s d y => and_congr_right fun m =>
    exists_congr fun K => and_congr_right fun _ => and_congr_right fun _ => ⟨fun t i j => t _ (d1 y m) j i, fun t F f i j => ?_⟩⟩
  · rw [show c.f j (B y) = s * c.f j (B x) from congrFun e j, show c.f i (B y) = s * c.f i (B x) from congrFun e i]
    ring
  · obtain ⟨r, w575353, e⟩ := d2 y F f
    rw [e Γ _ _ (c.form i), e Γ _ _ (c.form j), mul_div_mul_left _ _ (pow_ne_zero _ w575353)]
    exact t j i
theorem w910270 (w962180 : w876214) (w685942 : w262357) (cr : w974965) (S : w911996) (ar : v724242 D.L D.y₀ Γ) : w170950 D.L D.y₀ Γ := by
  have h := w441847 v ar
  refine ⟨?_, fun c => ?_⟩
  · obtain ⟨r, k, u, c, b⟩ := cr D Γ ar
    obtain ⟨B, -, d2, d3⟩ := w685942 D
    choose f f1 f2 using fun i => (d3 Γ h.g1 k).2 _ (c.w457948 i).1.1 (c.w457948 i).2 (b i)
    have q : ∀ y F, w012146 D.L D.y₀ y F → w478944 (u y) fun i => f i F := fun y F t => let ⟨s, s0, e⟩ := d2 y F t
      ⟨_, pow_ne_zero k s0, funext fun i => (e Γ k _ (f1 i)).trans (congrArg _ (f2 i y t.1))⟩
    have n : ∀ y F, w012146 D.L D.y₀ y F → (fun i => f i F) ≠ 0 := fun y F t => let ⟨_, s0, e⟩ := q y F t
      e ▸ smul_ne_zero s0 (c.ne y t.1)
    exact ⟨⟨r, k, f, f1, fun y F t => Function.ne_iff.1 (n y F t), fun x F y G t t' m => (c.sep x t.1 y t'.1 (w864450 (q x F t)
      (w864450 (w096910 (n x F t) (n y G t') m) (w203803 (q y G t'))))).imp fun _ ⟨a, _, i, j⟩ => ⟨a, i ▸ j⟩⟩⟩
  · obtain ⟨u, a, b⟩ := w622782 v w685942 h.g1 c
    obtain ⟨s, t⟩ := w183156 v w962180 ar a S
    unfold dim v043199 w989219
    rw [h.e]
    exact ⟨s, fun T i d J j => have m := v805736.w446365.w253824 ((h.snd v).1 T i).1 j
      (t J m (Nat.le_zero.1 ((h.w788870 v i j).trans_eq d))).imp fun d w => (b s d J).2 ⟨m, w⟩⟩
omit v in
theorem w934646 {y} (m : y ∈ D.X) : IsLeast {U | w165908 D.L U y} (D.v804134 y) := ⟨(L.w958473 m).2, fun _ a => w731507 ⟨m, a⟩⟩

theorem all (fb : w811979) (sc : w152561) (w321856 : w696546) (w962180 : w876214) (w685942 : w262357) (w341874 : w447751) (ms : w167898) (cr : w974965) (dg : w969794) (c2 : w316151)
    (w910061 : w465120) (zp : w789668) (w040329 : ∃ S, w650551 S) : w042809 := fun n L J Γ m ar => by
  obtain ⟨S, w040329⟩ := w040329
  have h := w441847 v (D := ⟨n, L, J, m⟩) ar
  refine ⟨(w227120 v zp h).1, (w227120 v zp h).2, w751607 v zp h, v656763 v zp fb sc w321856 w962180 w685942 dg c2 w910061 S h.ar, w910270 v w962180 w685942 cr S h.ar,
    fun c s => ?_, fun c s => ?_⟩ <;> obtain ⟨u, a, b⟩ := w622782 v w685942 h.g1 c
  · obtain ⟨e, t⟩ := w670872 v w962180 h.ar a ms w040329 s
    refine ⟨2 * e, fun d y w => ?_⟩
    obtain ⟨i, j⟩ := (b s d y).1 w
    have q := w237743 (a.ne y i) j
    obtain ⟨γ, g, o⟩ := t d y i q
    have z := w893910 v.lv (h.g1 g) i
    obtain ⟨⟨l1, w079641⟩, w166225⟩ := h.v540313 v z
    refine ⟨γ, g, _, w934646 z, w475849.mono o (w869583 q e), (congrFun (congrFun (w057777 (D := ⟨n, L, J, m⟩)) _) _).symm ▸
      ⟨⟨l1, (congrArg (· ∈ _) (w303234 γ y)).mp (h.v308409 ((h.snd v).1 _ l1).1 (inv_mem g) w079641)⟩, fun T w =>
        w166225 ⟨w.1, h.v308409 ((h.snd v).1 T w.1).1 g w.2⟩⟩⟩
  · obtain ⟨e, t⟩ := v939934 v w962180 ms w341874 w040329 h.ar a s
    refine ⟨2 * e, fun d y U φ l p w w' => ?_⟩
    obtain ⟨i, j⟩ := (b s d y).1 w
    obtain ⟨i', j'⟩ := (b s d _).1 w'
    obtain rfl := l.unique (w934646 i)
    exact (t d y i φ p i' (w237743 (a.ne y i) j) (w237743 (a.ne _ i') j')).imp fun N o =>
      ⟨o.1, o.2.1.trans (w869583 (w237743 (a.ne y i) j) e), o.2.2⟩

end w581521.v405338
