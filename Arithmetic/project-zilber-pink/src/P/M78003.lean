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
  have h1 := hB 1 ⟨one_pos, le_rfl⟩
  have hB0 : 0 ≤ B := h1.1.trans h1.2
  have hA : AntitoneOn (fun x => g x - 2 * B * x) (Set.Ioo 0 (1 / 2)) := by
    intro x hx y hy hxy
    show g y - 2 * B * y ≤ g x - 2 * B * x
    rcases hxy.eq_or_lt with rfl | hlt
    · rfl
    have hs := hg.slope_mono_adjacent ⟨hx.1, by linarith [hx.2]⟩ ⟨one_pos, le_rfl⟩ hlt
      (by linarith [hy.2])
    rw [div_le_div_iff₀ (by linarith) (by linarith [hy.2])] at hs
    have hy' := hB y ⟨hy.1, by linarith [hy.2]⟩
    by_contra hc
    have hd : 0 < g y - g x := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - y by linarith [hy.2]) hd.le,
      mul_le_mul_of_nonneg_right (show g 1 - g y ≤ B by linarith) (sub_nonneg.2 hlt.le)]
  refine ⟨_, ((hA.tendsto_nhdsWithin_Ioo_right ⟨1 / 4, by norm_num, by norm_num⟩ ⟨B, ?_⟩).add
    ((tendsto_id.const_mul (2 * B)).mono_left nhdsWithin_le_nhds)).congr fun x => by simp⟩
  rintro _ ⟨x, hx, rfl⟩
  nlinarith [hB x ⟨hx.1, by linarith [hx.2]⟩, mul_nonneg hB0 hx.1.le]

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (F : Flat)
  (b : κ → v879065 A) (β : κ → ℝ) (a : ι → v879065 A) (α : ι → ℝ) (m : Matrix κ ι ℚ)

def w236196 (η : ℝ) : w930260 :=
  w482381 1 (fun k => ((b k).v563462 η).up (-β k)) (fun i => ((a i).v563462 η).up (α i)) m

def w631224 (η : ℝ) : (w482381 1 b a m).V → v297605 := (w236196 b β a α m η).y

def w450800 (η : ℝ) : ∀ v, (w482381 1 b a m).X v → ℝ := (w236196 b β a α m η).wt

theorem w016267 (η : ℝ) :
    w236196 b β a α m η =
      (w482381 1 b a m).w511638 (w631224 b β a α m η) (w450800 b β a α m η) (w482381 1 b a m).w579066 := rfl

theorem w522370 (x y θ : ℝ) :
    w631224 b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • w631224 b β a α m x + θ • w631224 b β a α m y := by
  funext v
  change w631224 b β a α m _ v = (1 - θ) • w631224 b β a α m x v + θ • w631224 b β a α m y v
  rcases v with (_ | _) | (_ | _) <;>
    simp only [w631224, w236196, w482381, v796793, w930260.up, v879065.w683382, v879065.up, v879065.v563462, Option.elim,
      Pi.add_apply, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr] <;> module

theorem w055808 (x y θ : ℝ) :
    w450800 b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • w450800 b β a α m x + θ • w450800 b β a α m y := by
  funext v o
  change w450800 b β a α m _ v o = (1 - θ) * w450800 b β a α m x v o + θ * w450800 b β a α m y v o
  rcases v with (_ | _) | (_ | _) <;> (try cases o) <;>
    simp only [w450800, w236196, w482381, v796793, w930260.up, v879065.w683382, v879065.up, v879065.v563462, Option.elim,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

theorem w349110 (x y : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (w236196 b β a α m ((1 - θ) * x + θ * y)).ex F 1 ≤
      (1 - θ) * (w236196 b β a α m x).ex F 1 + θ * (w236196 b β a α m y).ex F 1 := by
  have h := w930260.w289403 F (w482381 1 b a m) (w631224 b β a α m x) (w631224 b β a α m y)
    (w450800 b β a α m x) (w450800 b β a α m y) (w482381 1 b a m).w579066 (w482381 1 b a m).w579066 hθ one_pos
  rw [← w522370, ← w055808, ← add_mul, sub_add_cancel, one_mul] at h
  exact h.trans (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hθ.2) hθ.1 (w930260.w068577 ..)
    (w930260.w068577 ..) (sub_add_cancel 1 θ))

theorem w407589 (hF : F.w735106) {s : ℝ} (hs : 0 < s) (δ : ℝ) :
    (w482381 s (fun k => ((b k).v563462 δ).up (-(s * β k)))
      (fun i => ((a i).v563462 δ).up (s * α i)) m).ex F s =
      (w236196 b β a α m (δ / s)).ex F 1 := by
  have h := w616342 F hF hs 1 1 (fun k => ((b k).v563462 (δ / s)).up (-β k))
    (fun i => ((a i).v563462 (δ / s)).up (α i)) m
  simp only [w323304.w528092, w323304.w429633, mul_div_cancel₀ _ hs.ne', mul_one, mul_neg] at h
  exact h

theorem w903561 {η R B : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1) (hR : 0 ≤ R) (hb : ∀ k, (b k).w570589 ≤ R)
    (ha : ∀ i, (a i).w570589 ≤ R) (hB : ∀ k i, (v908891 1 ((b k).v563462 η) ((a i).v563462 η)).ex F 1 ≤ B) :
    (w236196 b β a α m η).ex F 1 ≤
      (∑ k, ∑ i, Real.exp ((α i + -β k) / (1 + 4 * R)) * B ^ (1 / (1 + 4 * R))) ^ (1 + 4 * R) := by
  have hG : 0 < 1 + 4 * R := by positivity
  rw [w930260.w100590 F hG one_pos, div_one]
  refine Real.rpow_le_rpow (w930260.w068577 ..) ((w232972 F zero_le_one
    (fun k => ((b k).v563462 η).up (-β k)) (fun i => ((a i).v563462 η).up (α i)) m
    (fun k => (v879065.w283652 _ hη.1.le).trans_le
      ((mul_le_of_le_one_left (v879065.w806102 _) hη.2).trans (hb k)))
    (fun i => (v879065.w283652 _ hη.1.le).trans_le
      ((mul_le_of_le_one_left (v879065.w806102 _) hη.2).trans (ha i)))
    hR le_rfl hG).trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)) hG.le
  rw [← w483122, w875455, w483122, w930260.w100590 F one_pos hG]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (w930260.w068577 ..) (hB k i) (by positivity))
    (Real.exp_pos _).le

end w357961.v174784.w222614
