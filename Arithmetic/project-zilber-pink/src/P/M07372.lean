import P.M20056
import P.M70462
import P.M89270
import P.M42052
import P.M34438
import P.M97688
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.Std
open Matrix Complex Filter Topology w581521.w926680
open W (w225675 w093127 w039537 w921278 w739545 w409063 w056596 w997872 w945785 w710748 v699051 w748115 w213904 w467740)
open w964983 (v930430 w731612 w379299)
open L (w656176)
open L (w932100 w261683 w381899 w229411 w619373)
open W (w137743)
open w964983.P (w293054 w893910 w744003 w088943)
variable {D₀ D D' : w063846} {γ : w473129 D.n} {x y : w295602 D.n ℝ} {l t α : w427199 D.n ℚ} {B Z : ℕ}
theorem w950301 (cn : w731612) (tr : w975152) (gp : v508713) (st : w710748) (w357546 : w584338) (w910061 : w747308) (w595371 : w738794) (sp : w399838.w059462.w883580) {η : ℝ} (w512593 : 0 < η) :
    w246695 (w185926 := (w399838.w930260.v836415 17)) (Sₜ := w399838.w930260.w856118 η) fun c D _ y t => ∃ c₁ ≤ c, w612121 c₁ η D y fun i => w093127 (t i) := fun D₀ y₀ t₀ C n => .up (.w095575 (j := 2) ((w763651 cn tr gp st w357546 w910061.w570199 w512593 D₀ y₀ t₀ C n).imp fun _ ⟨τ, h⟩ => ⟨τ, h⟩) fun R b s =>
  ⟨_, le_rfl, (), trivial, fun D ι X t a l u v => ⟨_, le_rfl, w399838.w930260.w082748.w763651 w595371 sp w910061.w570199 w512593 C b s D ι X t a l u v⟩⟩)
theorem w323899 (w595371 : w738794) (nm : w386569) : w961785 (w185926 := (w399838.w930260.v836415 9)) (Sₜ := w399838.w930260.w632472.top) fun c D => ∀ Z x y, w739545 D Z y → w056596 D 1 x y → w739545 D (2 ^ c * Z) x := fun n =>
  (nm n).v817128 fun c h => ⟨h.1, fun D l Z x y m k => ⟨k.1, fun a z => (m.2 a z).trans (by
    rw [Nat.cast_mul, mul_comm _ (Z : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left (((h.2 D l y m.1 x k.1).2.2.2.1 _).trans (mul_le_mul_of_nonneg_right ?_ (w842308 k.1 _)))
      Z.cast_nonneg
    rw [← ((w595371 D y m.1).2.2.1 x k.1).2.2.1, Nat.cast_pow, Nat.cast_two]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_le_one.2 (show v974390 D y x ≤ 1 from k.2.trans_eq (one_pow 2))]) c)⟩⟩
theorem w471315 (cn : w731612) (tr : w975152) (w595371 : w738794) (gp : v508713) (nm : w386569) (w357546 : w584338) (w857745 : w260610) (w821038 : w727830) (w292208 : w190459) (st : w710748)
    (w910061 : w747308) (sp : w399838.w059462.w883580) : w518817 := fun η w512593 D₀ y₀ t₀ C n => by
  obtain ⟨c, _, -, w457948⟩ := w950301 cn tr gp st w357546 w910061 w595371 sp w512593 D₀ y₀ t₀ C n
  obtain ⟨b, _, -, w910061⟩ := w910061 D₀ y₀ t₀ C n
  obtain ⟨w, _, -, w821038⟩ := w821038 D₀ y₀ t₀ C n
  obtain ⟨e, w292208⟩ := w292208 n
  obtain ⟨a, -, w456816⟩ := w323899 w595371 nm n
  refine ⟨c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e, (), trivial, fun D ι X t s l w747348 w583709 Γ Y B v k Z f w484959 p T q => ?_⟩
  obtain ⟨c₁, c1, w457948⟩ := w457948 D ι X t s l w747348 w583709
  obtain ⟨-, ⟨hy, -⟩, -, w910061⟩ := w910061 D ι X t s l w747348 w583709
  replace w821038 := w821038 D ι X t s l w747348 w583709
  replace w292208 := w292208 D X l s w747348.2.2.2.2.1
  replace w456816 := w456816 D l
  obtain ⟨p1, p2, w042049, w182631⟩ := w365333 (X := X) (k := k) (Z := Z) (b := b) (by omega) c1 p
  have w682313 := (Nat.pow_le_pow_left w182631 e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega)
    (Nat.le_add_left _ (c + (2 * a + 1) + (a + c + 4) * w))))
  have w450000 : 0 < k ∧ c₁ ≤ k ∧ c₁ ≤ c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e := by omega
  generalize c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e = c' at *
  generalize w039537 ι y₀ = y at *
  have w553964 := fun γ (m : γ ∈ Γ) => w233726 w857745 s (v.1 m)
  obtain ⟨-, g1, g2, -, w731638⟩ := gp D
  have w384715 : ∀ i l, w925012 D B (t i) l → ∃ α ∈ w997872 D, w093127 l * α = α * w093127 (t i) ∧ α *ᵥ y ∈ w409063 D (w093127 l) := fun i l ⟨α, m, e⟩ =>
    have e' : w093127 l * w093127 α = w093127 α * w093127 (t i) := (w932100 _ _).symm.trans ((congrArg w343542 e).trans (w932100 _ _))
    ⟨_, m.2.1, e', m.1.2.2.2 y hy, by rw [mulVec_mulVec, e', ← mulVec_mulVec, show w093127 (t i) *ᵥ y = y from (w910061 i).2.2.1]⟩
  letI : MulAction Γ {q : Fin 2 × w427199 D.n ℚ // w925012 D B (t q.1) q.2} :=
    { smul := fun γ q => ⟨(q.1.1, w277309 γ.1 * q.1.2 * w277309 γ.1⁻¹), w930779 gp (v.1 γ.2) (w553964 _ γ.2) q.2⟩
      one_smul := fun q => Subtype.ext (Prod.ext rfl (show w277309 1 * _ * w277309 1⁻¹ = _ by
        rw [inv_one, show w277309 1 = 1 from L.w533388, one_mul, mul_one]))
      mul_smul := fun γ δ q => Subtype.ext (Prod.ext rfl (show w656176 ℚ (γ.1 * δ.1) * _ * w656176 ℚ (γ.1 * δ.1)⁻¹ =
        w656176 ℚ γ.1 * (w656176 ℚ δ.1 * _ * w656176 ℚ δ.1⁻¹) * w656176 ℚ γ.1⁻¹ by simp only [_root_.mul_inv_rev, L.w283727, mul_assoc])) }
  obtain ⟨u, u1, w780697, w991243⟩ := w457948 k w450000.2.1 Γ {x | w739545 D (2 ^ a * Z) x} {q : Fin 2 × w427199 D.n ℚ // w925012 D B (t q.1) q.2} (·.1.1)
    (fun q => w093127 q.1.2) (fun q => f q.1.1 q.1.2)
    ⟨fun q x m => by
      obtain ⟨α, a1, a2, a3⟩ := w384715 _ _ q.2
      obtain ⟨z, -, w617143, w020316⟩ := (w731638 _ a3.1).2.2.1 x m.1
      have r := (w910061 _).2.2.2.2 B _ q.2
      have r := (w721950 r.1 r.2.1).1
      have cm : Commute (w093127 q.1.2) (ad D.L ℝ z) := (r.1.2 z).trans (by rw [w020316 _ r m.2 a3.2])
      exact ⟨_, (g2 _ (g1 z)).2.2 α a1, by rw [← mulVec_mulVec, ← w617143], by rw [← mul_assoc, cm.exp_right.eq, mul_assoc, a2, mul_assoc]⟩,
    fun h h1 h2 i => by
      obtain ⟨α, ⟨a1, a2, q, q0, w087246, a3⟩, w560602⟩ := w821038 _ h h1 (w870648 h2 (Nat.le_add_right _ (c₁ * k ^ 2)))
      have d : IsUnit α.det := Ne.isUnit fun z => (g2 _ a2).1.1.1.ne_zero (((Rat.castHom ℝ).map_det α).symm.trans (by rw [z, map_zero]))
      have e := nonsing_inv_mul_cancel_right α (α * t i) d
      refine ⟨⟨(i, _), α, ⟨a1, a2, q, q0, w087246.trans p1, a3⟩, e⟩, rfl, _, a2, (w932100 _ _).symm.trans ((congrArg w343542 e).trans
        (w932100 _ _)), fun v => (mul_le_mul_of_nonneg_right ?_ (w842308 h2.1 _)).trans (w560602 v)⟩
      exact_mod_cast Nat.le_add_left _ _,
    fun h h1 h2 q w087246 x m d => by
      have r := fun i => (w910061 _).2.2.2.2 B _ (q i).2
      obtain ⟨x', x1, w838305, w862646⟩ := w292208 ((X + B + 2) ^ b + B) (fun i => (q i).1.2) x (by omega) (fun i => ⟨(r i).1, (r i).2.2.imp
        fun _ z => ⟨z.1, z.2.1.trans (Nat.le_add_right _ _), z.2.2⟩, (m i).2⟩) (w870648 (w456816 _ _ _ h2 d) (by omega))
      refine ⟨x', fun i => ⟨w838305.1, w862646 i⟩, ?_, w838305.1, w838305.2.trans (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le
        (Nat.cast_pos.2 w450000.1) (Nat.cast_le.2 (by omega))) 2)⟩
      rw [(w087246 0).1, (w087246 1).1]
      exact T.2 (fun i => (q i).1.2) x' (fun i => (w087246 i).1.subst (motive := fun z => w925012 D B (t z) _) (q i).2) ⟨⟨w870648 x1.1 w682313, x1.2.1, x1.2.2.imp fun _ z =>
        ⟨z.1.trans w682313, z.2⟩⟩, w862646, h, h1, fun i => (w087246 i).2⟩,
    fun γ m => ⟨w553964 γ m, fun _ => w720317 (v.1 m), fun x n e => congrArg Subtype.val (w964983.P.v456095 w229411 dvd_rfl n ⟨γ, v.1 m⟩ e)⟩,
    fun r => (fin hy r).subset fun γ m => ⟨v.1 m.1, m.2⟩,
    fun γ q => ⟨rfl, by
      change w343542 (w277309 γ.1 * q.1.2 * w277309 γ.1⁻¹) * _ = _
      rw [w932100, w932100, w280287, w280287, mul_assoc, (w619373 γ.1).2, mul_one]; rfl, fun x m => (T.1 _ _ q.2 x m).2 γ γ.2⟩,
    fun z => ⟨let ⟨_, _, _, m⟩ := w384715 _ _ z.2; (T.1 _ _ z.2 _ m).1.1, q _ _ z.2⟩⟩
  exact ⟨u, w488675 cn u1 w780697, fun x m => (w780697 x m).1.trans (Nat.cast_le.2 w450000.2.2), fun i l m x n z => w991243 ⟨(i, l), m⟩ x n fun _ => w456816 _ _ _ z⟩
end w581521.w569026.Std
