module

public import P.M03255
import P.M99404
import P.M15542

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w222614

theorem w588898 {g : ℝ → ℝ} {B : ℝ} (hg : ConvexOn ℝ (Set.Ioc 0 1) g)
    (hB : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g x ∧ g x ≤ B) : ∃ L, Tendsto g (𝓝[>] 0) (𝓝 L) := by
  have hB0 : 0 ≤ B := (hB 1 ⟨one_pos, le_rfl⟩).1.trans (hB 1 ⟨one_pos, le_rfl⟩).2
  have anti : AntitoneOn (fun x => g x - 2 * B * x) (Set.Ioo 0 (1 / 2)) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hy1 : y < 1 := by linarith [hy.2]
    have h1 := hg.slope_mono_adjacent ⟨hx.1, (hlt.trans hy1).le⟩ ⟨one_pos, le_rfl⟩ hlt hy1
    have h2 : (g 1 - g y) / (1 - y) ≤ 2 * B := by
      rw [div_le_iff₀ (sub_pos.2 hy1)]
      nlinarith [(hB 1 ⟨one_pos, le_rfl⟩).2, (hB y ⟨hy.1, hy1.le⟩).1, hy.2]
    have h3 := (div_le_iff₀ (sub_pos.2 hlt)).1 (h1.trans h2)
    change g y - 2 * B * y ≤ g x - 2 * B * x
    linarith
  have bdd : BddAbove ((fun x => g x - 2 * B * x) '' Set.Ioo 0 (1 / 2)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := (hB x ⟨hx.1, by linarith [hx.2]⟩).2
    have := mul_nonneg hB0 hx.1.le
    change g x - 2 * B * x ≤ B
    linarith
  have h1 := anti.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 one_half_pos) bdd
  have h2 : Tendsto (fun x : ℝ => 2 * B * x) (𝓝[>] 0) (𝓝 (2 * B * 0)) :=
    (tendsto_id.const_mul _).mono_left nhdsWithin_le_nhds
  exact ⟨_, (h1.add h2).congr fun x => sub_add_cancel _ _⟩

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (F : Flat)
  (b : κ → v879065 A) (β : κ → ℝ) (a : ι → v879065 A) (α : ι → ℝ) (m : Matrix κ ι ℚ)

def w236196 (η : ℝ) : w930260 := w482381 1 (fun k => ((b k).v563462 η).up (-β k)) (fun i => ((a i).v563462 η).up (α i)) m

def w631224 (η : ℝ) : (w482381 1 b a m).V → v297605 := (w236196 b β a α m η).y

def w450800 (η : ℝ) : ∀ v, (w482381 1 b a m).X v → ℝ := (w236196 b β a α m η).wt

theorem w016267 (η : ℝ) :
    w236196 b β a α m η = (w482381 1 b a m).w511638 (w631224 b β a α m η) (w450800 b β a α m η) (w482381 1 b a m).w579066 := rfl

theorem w522370 (x y θ : ℝ) :
    w631224 b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • w631224 b β a α m x + θ • w631224 b β a α m y := by
  funext v
  rcases v with (_ | l) | (_ | l)
  · change (0 : v297605) + !₂[0, 1] = (1 - θ) • ((0 : v297605) + !₂[0, 1]) + θ • ((0 : v297605) + !₂[0, 1])
    module
  · change ((1 - θ) * x + θ * y) • (b l.1).d l.2 + !₂[0, 1] =
      (1 - θ) • (x • (b l.1).d l.2 + !₂[0, 1]) + θ • (y • (b l.1).d l.2 + !₂[0, 1])
    module
  · change (0 : v297605) = (1 - θ) • (0 : v297605) + θ • (0 : v297605)
    module
  · change ((1 - θ) * x + θ * y) • (a l.1).d l.2 = (1 - θ) • (x • (a l.1).d l.2) + θ • (y • (a l.1).d l.2)
    module

theorem w055808 (x y θ : ℝ) :
    w450800 b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • w450800 b β a α m x + θ • w450800 b β a α m y := by
  have hw (p q : ℝ) : ((1 - θ) * x + θ * y) * p + q = (1 - θ) * (x * p + q) + θ * (y * p + q) := by ring
  have hw' (p : ℝ) : ((1 - θ) * x + θ * y) * p = (1 - θ) * (x * p) + θ * (y * p) := by ring
  have h0 : (0 : ℝ) = (1 - θ) * 0 + θ * 0 := by ring
  funext v
  rcases v with (_ | l) | (_ | l)
  · exact funext fun k => hw _ _
  · exact funext fun o => o.rec h0 fun _ => hw' _
  · exact funext fun i => hw _ _
  · exact funext fun o => o.rec h0 fun _ => hw' _

theorem w349110 (x y : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (w236196 b β a α m ((1 - θ) * x + θ * y)).ex F 1 ≤
      (1 - θ) * (w236196 b β a α m x).ex F 1 + θ * (w236196 b β a α m y).ex F 1 := by
  have h := w930260.w289403 F (w482381 1 b a m) (w631224 b β a α m x) (w631224 b β a α m y) (w450800 b β a α m x)
    (w450800 b β a α m y) (w482381 1 b a m).w579066 (w482381 1 b a m).w579066 hθ one_pos
  rw [← w522370, ← w055808, ← add_mul, sub_add_cancel, one_mul, ← w016267, ← w016267, ← w016267] at h
  exact h.trans (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hθ.2) hθ.1 (w930260.w068577 ..)
    (w930260.w068577 ..) (sub_add_cancel ..))

theorem w407589 (hF : F.w735106) {s : ℝ} (hs : 0 < s) (δ : ℝ) :
    (w482381 s (fun k => ((b k).v563462 δ).up (-(s * β k))) (fun i => ((a i).v563462 δ).up (s * α i)) m).ex F s =
      (w236196 b β a α m (δ / s)).ex F 1 := by
  rw [w236196, ← w616342 F hF hs 1 1]
  simp only [w323304.w528092, w323304.w429633, mul_div_cancel₀ δ hs.ne', mul_one, mul_neg]

theorem w978868 (s G c d : ℝ) (t u : v879065 A) :
    (v908891 s (t.up d) (u.up c)).ex F G = Real.exp ((c + d) / G) * (v908891 s t u).ex F G := by
  rw [← w483122, ← w483122, w875455]

theorem w903561 {η R B : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1) (hR : 0 ≤ R) (hb : ∀ k, (b k).w570589 ≤ R)
    (ha : ∀ i, (a i).w570589 ≤ R) (hB : ∀ k i, (v908891 1 ((b k).v563462 η) ((a i).v563462 η)).ex F 1 ≤ B) :
    (w236196 b β a α m η).ex F 1 ≤
      (∑ k, ∑ i, Real.exp ((α i + -β k) / (1 + 4 * R)) * B ^ (1 / (1 + 4 * R))) ^ (1 + 4 * R) := by
  have hG : 0 < 1 + 4 * R := by positivity
  have w062432 (e : v879065 A) (he : e.w570589 ≤ R) (c : ℝ) : ((e.v563462 η).up c).w570589 ≤ R :=
    (e.w283652 hη.1.le).trans_le ((mul_le_of_le_one_left e.w806102 hη.2).trans he)
  rw [w930260.w100590 F hG one_pos, div_one]
  refine Real.rpow_le_rpow (w930260.w068577 ..) ?_ hG.le
  refine (w232972 F zero_le_one _ _ m (fun k => w062432 _ (hb k) _) (fun i => w062432 _ (ha i) _) hR le_rfl hG).trans
    (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)
  rw [w978868, w930260.w100590 F one_pos hG]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (w930260.w068577 ..) (hB k i) (by positivity)) (Real.exp_pos _).le

end w357961.v174784.w222614
