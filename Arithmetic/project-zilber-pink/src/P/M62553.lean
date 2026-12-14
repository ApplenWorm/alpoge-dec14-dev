import P.M34315
import P.M68622
import P.M20089
import P.M90940
import P.M75445
import P.M25418
import P.M02019
import P.M57920
import P.M52969

set_option autoImplicit false
noncomputable section
namespace w399838.W.w006174
open Matrix w581521 w581521.w926680 w399838.w059462
open w581521.W (w225675 w093127 w039537 w739545 w409063 v699051 w748115 w137743)
open w399838.K (w975141 w219439 o097893)

def w132959 : Prop := ∀ (D₀ : w063846) y₀ (s : w427199 D₀.n ℚ) P₀ n R, w224615 D₀ R → n ≤ R → w436018 ℝ R y₀ → w599178 R s → v699051 D₀ → y₀ ∈ D₀.X →
  (∀ ω ∈ w137743 D₀, ω * s = s * ω) → v413950 D₀ P₀ → (∀ W : Submodule ℝ (w295602 D₀.n ℝ), (∀ x ∈ W, P₀ *ᵥ x = x ∧ x ⬝ᵥ w825663 D₀.L ℝ *ᵥ x = 0 ∧
    ∀ v ∈ D₀.pp y₀, w093127 s *ᵥ v = v → ad D₀.L ℝ v *ᵥ x ∈ W) → W = ⊥) → ∀ (D : w063846) ι (Y : ℕ) (t : w427199 D.n ℚ), v699051 D → D.n ≤ n → w748115 D₀ D ι Y Y →
  t * ι = ι * s → (∀ ω ∈ w137743 D, ω * t = t * ω) → ∀ l α, N.v298013 D α → l * α = α * w093127 t → v601406 D l (α *ᵥ w039537 ι y₀) → ∀ (Z k : ℕ) f, 0 < k → D.w750543 f →
  (∀ x ∈ w409063 D l, w225675 D k f x ≤ 1) → ∀ x ∈ w409063 D l, w739545 D Z x →
    ∃ x' ∈ w409063 D l, w739545 D ((Y + 2) ^ A 892 R) x' ∧ w225675 D k f x ≤ (Y + Z + 2) ^ (A 892 R * k) * w225675 D k f x'

theorem w309379 (nd : w059462.w278384) (w597550 : w059462.w119097) (w293067 : w810138.N.w679189) (w079641 : w810138.v972529) : w132959 := by
  intro D₀ y₀ s P₀ n R h l ay sq s₀ m c i w D ι Y t s₁ l' w910061 e c' u α a e' v Z k f
  have b := h.1
  have : w219439 (w975141 b) D.n 0 := ⟨l'.trans l⟩
  obtain ⟨P₁, i₁, r₁⟩ := w944558.w403806 (F := A 9) ⟨(ack_mono_right 6).iterate 9, fun _ => le_rfl⟩ D₀ y₀ (w093127 s) P₀ R b ⟨h.2.1.1, fun i j k => by
    simpa [ad, Pi.single_apply] using h.2.1.2 i j k⟩ ay (fun j => K.P.w174985 (Rat.castHom ℝ) (sq j.1 j.2.1)) m i w
  rw [show w733626 (A 9) R = A 891 R from (congrFun (Function.iterate_mul (ack 6) 9 99) R).symm] at r₁
  obtain ⟨P₂, i₂, r₂⟩ := w038516.w499272 D₀ D ι Y Y _ y₀ s t P₁ s₀ s₁ w910061 m e c c' i₁ r₁
  obtain ⟨i₃, r₃⟩ := w038516.w957785 D _ _ _ u P₂ α a e' i₂ r₂
  have dt := w910061.2.2.2.2.1
  exact nd D _ u _ (A 891 R) _ _ Y Z k (w335936 D.n) f (w597550 _ _ (o097893 (w975141 b) _ 891)) (Nat.cast_le.2 (by
    unfold w335936 w810138.N.v040221; exact o097893 (w975141 b) _ 891)) (w894435 w293067 w079641 _) (o097893 (w975141 b) _ 891) (w708359 _ D Y le_rfl s₁ dt) s₁ dt v i₃ r₃
    ((w975589 (w693945.w220534 b (by omega))).trans_eq (congrArg _ w693945.w400815))

theorem w772414 {n : ℕ} : w093127 (1 : w427199 n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
variable (h : w132959) {D₀ : w063846} {n R : ℕ} (a : w224615 D₀ R) (l : n ≤ R)
include h a l
theorem w139522 (s₀ : v699051 D₀) (D : w063846) (ι) (X Z k : ℕ) (f) (s : v699051 D) (l' : D.n ≤ n) (w910061 : w748115 D₀ D ι X X) (w450000 : 0 < k) (m : f ∈ D.w414667)
    (b : ∀ y ∈ D.X, w225675 D k f y ≤ 1) (x) (t : w739545 D Z x) :
    ∃ y, w739545 D ((X + 2) ^ A 892 R) y ∧ w225675 D k f x ≤ (X + Z + 2) ^ (A 892 R * k) * w225675 D k f y := by
  have w253539 : D₀.y₀ ∈ D₀.X := mem_connectedComponentIn D₀.mem
  have w109143 : N.v298013 D (1 : w427199 D.n ℝ) := ⟨by simp, by simp⟩
  refine (h D₀ D₀.y₀ 1 1 n R a l a.2.2 (fun i j => w930260.w718058 ?_) s₀ w253539 (by simp) ⟨fun z => s₀.1 (by rw [← one_mulVec D₀.y₀, z, zero_mulVec]),
    mul_one _, by simp⟩ (fun W k => J.w497739 W fun x m => ⟨(k x m).2.1, fun v p => (k x m).2.2 v p (by rw [w772414, one_mulVec])⟩) D ι X 1 s l' w910061
    (by simp) (by simp) 1 1 w109143 (by rw [w772414]) ⟨⟨w109143, by simp⟩, mul_one _, one_mulVec _, by rw [one_mulVec]; exact w910061.2.2.2.1 _ w253539⟩ Z k f w450000 m.1
    (fun y m => b y m.1) x ⟨t.1, one_mulVec x⟩ t).imp fun _ => And.right
  have : 1 ≤ R := le_trans (by norm_num) a.1
  rw [one_apply]
  split_ifs
  exacts [⟨this, this⟩, ⟨R.zero_le, this⟩]
theorem w341556 (w910061 : w569026.w040726) (hk : w569026.w342847) {y₀ t₀} (c : w926680.v468098 D₀ y₀ t₀) (ay : w436018 ℝ R y₀) (sq : ∀ i, w599178 R (t₀ i)) (D : w063846) (ι X t) (s : v699051 D)
    (l' : D.n ≤ n) (b : w748115 D₀ D ι X X) (e : W.w213904 D ι t₀ t) (i : Fin 2) : w569026.w031794 (A 892 R) D X t i := by
  intro B Z k f w450000 hf u w384715 x m w236842 w456816
  obtain ⟨_, _, -, hB⟩ := w910061 D₀ y₀ t₀ c n
  obtain ⟨_, hH⟩ := hk n
  obtain ⟨-, -, ty, -, q⟩ := (hB D ι X t s l' b e).2.2.2 i
  obtain ⟨u1, w780697, w991243⟩ := q B u w384715
  obtain ⟨α, ⟨-, g, -⟩, eα⟩ := w384715
  have w425014 : w964983.w379299 D (w093127 α) := connectedComponentIn_subset {g : w427199 D.n ℝ | w964983.w379299 D g} 1 g
  have w425090 : w093127 u * w093127 α = w093127 α * w093127 (t i) := by rw [← w569026.w105491, ← w569026.w105491, eα]
  obtain ⟨P, p1, p2, w042049, w182631⟩ := c.nd i
  exact h D₀ y₀ (t₀ i) P n R a l ay (sq i) c.w996675.1 c.w996675.2.2.2 (c.inv i).2.2.1 ⟨p2, w042049, w569026.w941294 D₀ P p1⟩ w182631 D ι X (t i) s l' b
    (e i).1 (e i).2 _ _ w425014.1 w425090 ⟨(hH D X l' s b.2.2.2.2.1 _ u 0 0 u1 w991243).1, by rw [← w569026.w105491, w780697, w772414], by
      rw [mulVec_mulVec, w425090, ← mulVec_mulVec]; exact congrArg _ ty, w425014.2 _ (b.2.2.2.1 _ c.w996675.2.2.2)⟩ Z k f w450000 hf w236842 x m w456816

end w399838.W.w006174
