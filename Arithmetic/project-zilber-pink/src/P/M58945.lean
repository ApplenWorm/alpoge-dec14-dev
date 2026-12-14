import P.M33635
import P.M89270
import P.M97688
import P.M41652
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.V
open Matrix w581521.L w581521.w926680 w581521.w964983.P w581521.w569026.w708367 w810138.w250134
open W (w093127 w039537 v699051 w748115 w921278 w739545 w467740 w409063 w225675 w997872 w056596 w770704 w753326)
open w964983 (v930430 v376252 w731612 w379299)
variable {D : w063846} {Γ : Subgroup (w473129 D.n)} {γ : w473129 D.n} {l : w427199 D.n ℚ} {x y z : w295602 D.n ℝ} {B T k k₀ Y : ℕ} {f g u : w295602 D.n ℝ → ℂ}
def w632373 : Prop := w278842 (w185926 := (w399838.w930260.v836415 40)) (Sₜ := w399838.w930260.w632472.top) fun c D X => ∀ (Z k : ℕ) (s : Finset (w295602 D.n ℝ)), (∀ y ∈ s, w739545 D Z y) → (X + Z + 2) ^ c ≤ k → ∃ u,
  w380327 D (D.w499190 3) 1 k u ∧ (∀ x ∈ D.X, w225675 D k u x ≤ 1) ∧ ∀ y ∈ s, 1 ≤ ((s.card + 2) ^ c : ℕ) * w225675 D k u y
theorem w632373.w570199 : w632373  → w044606  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w632373.coe : Coe (w632373 ) (w044606 ) := ⟨w632373.w570199⟩
theorem w035686 (w794211 : w294860) : w632373 := fun n => by
  obtain ⟨c, hc⟩ := w794211 n
  obtain ⟨a, ha⟩ : w399838.w930260.w497977 fun W => 4 * (W * (W * c) + 1) := .v376620 <| show w497977 _ from by
    repeat first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  refine ⟨c + a + 1, fun D X hn s hX Z k S hS hk => ?_⟩
  have w475049 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ X + Z + 2 by omega).trans ((Nat.le_self_pow (by omega) _).trans hk)
  have : ∀ y : S, ∃ u, w380327 D (D.w499190 3) 1 k u ∧ (∀ x ∈ D.X, w225675 D k u x ≤ c) ∧ 2 * (1 / 4) ≤ w225675 D k u y := fun y => by
    obtain ⟨u, u1, w780697, w991243⟩ := hc D X hn s hX Z k y 1 0 (hS _ y.2) ((Nat.pow_le_pow_right (by omega) (by omega)).trans hk)
      norm_one.le fun v => by simp
    refine ⟨u, w484330.2 u1, w780697, ?_⟩
    have p := w991243 y (w652212 (hS _ y.2).1)
    have q := norm_sub_norm_le 1 (u y * D.w825404 (w964983.w595371 D y) y ^ k / (√(v376252 D y ^ k) : ℝ))
    have r : (1 : ℝ) / k ^ 3 ≤ 1 / 2 ^ 3 := by gcongr
    rw [_root_.zero_apply, sub_zero, norm_sub_rev] at p
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_div_assoc, norm_one,
      show ‖D.w825404 (w964983.w595371 D y) y‖ = v376252 D y from rfl, Real.div_sqrt] at q
    unfold w225675
    linarith
  choose u u1 w780697 w991243 using this
  obtain ⟨b, hb⟩ := v918387 (fun q p : S => u q p * (√(v376252 D p ^ k) : ℝ)) fun p => (w991243 p).trans_eq (w362796 _).symm
  have e : ∀ x, w225675 D k (∑ q, ((b q : ℕ) : ℂ) • u q) x = ‖∑ q, ((b q : ℕ) : ℂ) * (u q x * (√(v376252 D x ^ k) : ℝ))‖ := fun x => by
    rw [← w362796, Finset.sum_apply, Finset.sum_mul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have C0 : (0 : ℝ) < S.card * (S.card * c) + 1 := by positivity
  refine ⟨_, w184853 (Finset.sum_induction (fun q => ((b q : ℕ) : ℂ) • u q) (w380327 D (D.w499190 3) 1 k) (fun _ _ => w239409)
    w263818 (s := Finset.univ) fun q _ => w184853 (u1 q) _) (((S.card * (S.card * c) + 1 : ℝ)⁻¹ : ℝ) : ℂ),
    fun x m => ?_, fun y m => ?_⟩
  · rw [w578968 C0, div_le_one C0, e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (S.card * c : ℝ) fun q _ => ?_).trans (by simp))
    rw [norm_mul, w362796, Complex.norm_natCast]
    exact mul_le_mul (Nat.cast_le.2 (by simpa using (b q).is_le)) (w780697 q x m) (w801086 _ _ _ _) (Nat.cast_nonneg _)
  · rw [w578968 C0, ← mul_div_assoc, one_le_div C0, e]
    have p : 4 * (S.card * (S.card * c) + 1) ≤ (S.card + 2) ^ (c + a + 1) :=
      le_trans (by dsimp only; gcongr <;> omega) ((ha (S.card + 2) (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    refine le_trans ?_ (mul_le_mul (Nat.cast_le.2 p) (hb ⟨y, m⟩) (by norm_num) (Nat.cast_nonneg _))
    push_cast
    linarith
def w162968 : Prop := w278842 (w185926 := (w399838.w930260.v836415 48)) (Sₜ := w399838.w930260.w632472.top) fun c D X => ∀ Γ Y k v, w816164 D Γ Y → w534867 D Γ k v → ∃ y, w739545 D ((X + Y + k + 2) ^ c) y ∧ ∀ x x',
  w056596 D (1 / ((X + Y + k + 2) ^ c : ℕ)) x y → w056596 D (1 / ((X + Y + k + 2) ^ c : ℕ)) x' x → v x' ≠ 0
theorem w162968.w570199 : w162968  → w940528  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w162968.coe : Coe (w162968 ) (w940528 ) := ⟨w162968.w570199⟩
theorem w826721 (cn : w731612) (w924829 : F.w311857) (w595371 : w738794) (nm : w386569) (w377640 : w325972) (w361913 : w537372) (dec : w731156) (w994276 : w753326) (w794211 : w294860) : w162968 := fun n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, h2⟩, ⟨c₃, h3⟩, c₄, h4⟩ := w377640 n, w035686 w794211 n, dec n, w994276 n
  obtain ⟨c, hc⟩ : w399838.w930260.w497977 fun W => (W + 2 + (W + (W + 1) ^ c₁) ^ c₂) ^ c₃ + 4 * (c₄ * ((W + (W + 1) ^ c₁) ^ c₂ + W)) := .v376620 <| show w497977 _ from by
    repeat first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  refine ⟨c, fun D X hn s hX Γ Y k v L ⟨v1, y, m, v2⟩ => ?_⟩
  obtain ⟨y₁, -, t, -⟩ := h1 D X hn s hX 1 1 _ (w478177 D) w218927 (w372331.2 w350410)
  have hT := hc (X + Y + k + 2) (by omega)
  obtain ⟨k₀, e⟩ : ∃ k₀, k₀ = (X + Y + k + 2 + (X + Y + k + 2 + 1) ^ c₁) ^ c₂ := ⟨_, rfl⟩
  have p := Nat.pow_le_pow_left (show X + 1 + 2 ≤ X + Y + k + 2 + 1 by omega) c₁
  obtain ⟨u, u1, w780697, w991243⟩ := h2 D X hn s hX _ k₀ {y₁} (by simpa using t) ((Nat.pow_le_pow_left (by omega) _).trans e.ge)
  have w450000 : 0 < k₀ := by rw [e]; positivity
  have w744651 : 0 < (X + Y + k + 2) ^ c := by positivity
  simp only [← e] at hT
  generalize (X + Y + k + 2) ^ c = T at *
  obtain ⟨C, hC⟩ := w236842 cn w595371 nm w377640 w361913 dec s L (w478177 D) w218927 v1 w450000 u1 w780697
  obtain ⟨C, hC⟩ := Real.exists_isLUB ((Set.nonempty_of_mem (w372331.2 m)).image (w225675 D (k₀ + k) (u * v)))
    ⟨C, Set.forall_mem_image.2 hC⟩
  obtain ⟨-, -, -, -, _, _, G, -⟩ := cn D
  have C0 : 0 < C := lt_of_not_ge fun n => (w403806 w924829 D u v u1.1.1 v1.1.1 fun x q => norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left
    ((hC.1 ⟨x, w372331.2 q, rfl⟩).trans n) (Real.sqrt_pos.2 (pow_pos (G x q).1 _)))).elim
      (fun z => w385314 (w991243 _ (Finset.mem_singleton_self _)) (z _ t.1)) fun z => v2 (z y m)
  obtain ⟨g1, z, w617143, w020316⟩ := v370353 hC C0
  have g := w184853 (w370546 L.1 u1 v1) ((C⁻¹ : ℝ) : ℂ)
  have w456816 := of_not_not fun n => ((h3 D X hn s hX Γ Y 1 1 _ 1 _ L (w478177 D) (mul_one 1) w218927 (by omega) g g1 z w617143
    n).trans w755921).not_gt w020316
  refine ⟨z, w526998 w456816 ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_right _ _).trans hT)), fun x x' a b o => ?_⟩
  have w := fun x y a (b : y ∈ D.X) => abs_le.1 (h4 D hn _ _ _ (1 / T) (w425014 (w478177 D)) (w665867 (mul_one 1)) g.1.1 (by omega)
    (by positivity) g1 x (w372331.2 (And.left a)) y (w372331.2 b) a)
  have r : (c₄ : ℝ) * (k₀ + k : ℕ) * (1 / T) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast le_trans (by gcongr; omega) ((Nat.le_add_left _ _).trans hT)
  have o' : w225675 D (k₀ + k) (((C⁻¹ : ℝ) : ℂ) • (u * v)) x' = 0 := by simp [w225675, o]
  linarith [(w x z a w617143.1).1, (w x' x b a.1).1]
theorem w567158 (w504903 : w162968) (w292208 : w190459) : w156051 := fun n => by
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := w504903 n, w292208 n
  obtain ⟨c, hc⟩ : w399838.w930260.w497977 fun W => (W + W ^ c₁) ^ c₂ := .v376620 <| show w497977 _ from by
    repeat first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  refine ⟨c, fun D X hn s hX Γ Y k f L h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, t, p⟩ := h1 D X hn s hX Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨x', w087246, w105579, -⟩ := h2 D X hn s hX _ (fun _ => 1) x (by positivity) (fun _ => ⟨w478177 D,
    w278755 w218927 (Nat.one_le_pow _ _ (by omega)), (w372331.2 t.1).2⟩) t
  exact p x x' (w652212 t.1) w105579 (z _ (w871686 w087246 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))))
def w848144 : Prop := w246695 (w185926 := (w399838.w930260.v836415 48)) (Sₜ := w399838.w930260.w632472.top) fun c D X y₀ _ => ∀ (T : ℕ) y, 0 < T → w739545 D T y → ∃ α, w300119 D ((X + T + 2) ^ c) α ∧ w056596 D (1 / T) (w039537 α y₀) y
theorem w848144.w570199 : w848144  → w472343  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w848144.coe : Coe (w848144 ) (w472343 ) := ⟨w848144.w570199⟩
theorem w842189 (gp : v508713) (nm : w386569) (w552296 : w727830) : w848144 := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, _, -, h1⟩, c₂, c0, h2⟩ := w552296 D₀ y₀ t₀ C n, nm n
  obtain ⟨c, hc⟩ : w399838.w930260.w497977 fun W => (W + c₂ * W ^ 2) ^ c₁ := .v376620 <| show w497977 _ from by
    repeat first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E T y w744651 w456816 => ?_⟩
  have m := b.2.2.2.1 _ C.w996675.2.2.2
  obtain ⟨v, -, e, -⟩ := ((gp D).2.2.2.2 _ m).2.2.1 y w456816.1
  obtain ⟨α, a, p⟩ := h1 D ι X t s hn b E (c₂ * T ^ 2) _ ((gp D).2.1 v) (e ▸ w526998 w456816 (by nlinarith))
  have q := (p _).trans (h2 D hn _ m _ m).2.2.2.2.2.2.1
  have r := Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (show T ≤ X + T + 2 by omega) 2)
  rw [sub_mulVec, ← e] at q
  refine ⟨α, ⟨a.1, a.2.1, w278755 a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, a.1.2.2.2 _ m, ?_⟩
  rw [_root_.one_div_pow, le_div_iff₀' (by positivity)]
  push_cast at q
  exact le_of_mul_le_mul_left (((mul_assoc _ _ _).symm.trans_le q).trans_eq (mul_one _).symm) (Nat.cast_pos.2 c0)
theorem w171425 (w504903 : w162968) (w962180 : w848144) : w407491 := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, c₂, _, -, h2⟩ := w504903 n, w962180 D₀ y₀ t₀ C n
  obtain ⟨c, hc⟩ : w399838.w930260.w497977 fun W => (W + W ^ c₁) ^ c₂ := .v376620 <| show w497977 _ from by
    repeat first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k v L h => ?_⟩
  obtain ⟨x, w456816, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k v L h
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) w456816
  exact ⟨α, ⟨a.1, a.2.1, w278755 a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, p x _ (w652212 w456816.1) q⟩
theorem w242207 (w504903 : w162968) (w962180 : w848144) (w292208 : w190459) (w261767 : w747308) : w416958 := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, _, -, h2⟩, ⟨c₃, h3⟩, ⟨c₄, _, -, h4⟩, w319233, h5⟩ := w504903 n, w962180 D₀ y₀ t₀ C n, w292208 n, w261767 D₀ y₀ t₀ C n, w015499 n
  obtain ⟨c, hc⟩ : w399838.w930260.w497977 fun W => (W + W ^ c₁) ^ c₂ +
    (W + (W ^ c₁ + (W + (W + W ^ c₁) ^ c₂) ^ c₄ + (W + (W + W ^ c₁) ^ c₂ + W ^ c₄) ^ w319233)) ^ c₃ := .v376620 <| show w497977 _ from by
    repeat first | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k B f L hB h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, w456816, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) w456816
  obtain ⟨-, w450000, -, w456038⟩ := h4 D ι X t s hn b E
  obtain ⟨-, -, w456038, -, w475049⟩ := w456038 0
  replace hB := (hc _ (by omega)).trans hB
  dsimp only at hB
  have w468464 : X + 2 ≤ X + Y + k + 2 := by omega
  have w744651 : 0 < (X + Y + k + 2) ^ c₁ := by positivity
  generalize X + Y + k + 2 = W at *
  generalize W ^ c₁ = T at *
  have a' := w278755 a.2.2 (Nat.pow_le_pow_left (show X + T + 2 ≤ W + T by omega) c₂)
  generalize (W + T) ^ c₂ = B₁ at *
  have e : α * t 0 * α⁻¹ * α = α * t 0 := by rw [mul_assoc, mul_eq_one_comm.1 (w439204 a.1), mul_one]
  obtain ⟨w674330, -, w399631⟩ := w475049 B₁ _ ⟨α, ⟨a.1, a.2.1, a'⟩, e⟩
  have r1 := Nat.pow_le_pow_left (show X + B₁ + 2 ≤ W + B₁ by omega) c₄
  have r2 := Nat.pow_le_pow_left (show X + B₁ + W ^ c₄ + 2 ≤ W + B₁ + W ^ c₄ by omega) w319233
  obtain ⟨x', w087246, w105579, w358612⟩ := h3 D X hn s b.2.2.2.2.1 (T + (W + B₁) ^ c₄ + (W + B₁ + W ^ c₄) ^ w319233) (fun _ => α * t 0 * α⁻¹)
    (w039537 α (w039537 ι y₀)) (by omega) (fun _ => ⟨w674330, w278755 w399631 (by omega), by rw [← w528135 _ α, e, w528135, w456038]⟩)
    (w526998 ((h5 D X hn s b.2.2.2.2.1 B₁ α _ (W ^ c₄) a.1 a').2.2.2.1 (w526998 w450000 (Nat.pow_le_pow_left w468464 _))) (by omega))
  exact p _ x' q (w885135 w105579 w744651 (by omega)) (z _ _ ⟨α, ⟨a.1, a.2.1, w278755 a' (by omega)⟩, e⟩ (w358612 0)
    (w871686 w087246 ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_left _ _).trans hB))))
section
variable (cn : w731612) (w924829 : F.w311857) (w595371 : w738794) (nm : w386569) (w377640 : w325972) (w361913 : w537372) (dec : w731156) (w994276 : w753326) (w794211 : w294860)
include cn w924829 w595371 nm w377640 w361913 dec w994276 w794211
theorem w234809 (gp : v508713) (w552296 : w727830) : w407491 := w171425 (w826721 cn w924829 w595371 nm w377640 w361913 dec w994276 w794211) (w842189 gp nm w552296)
theorem w734014 (gp : v508713) (w552296 : w727830) (w292208 : w190459) (w261767 : w747308) : w416958 := w242207 (w826721 cn w924829 w595371 nm w377640 w361913 dec w994276 w794211) (w842189 gp nm w552296) w292208 w261767
end
end w581521.w569026.V
