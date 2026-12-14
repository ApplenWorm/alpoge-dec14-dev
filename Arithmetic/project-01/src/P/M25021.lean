import P.M17918
import P.M61791
import P.M41528
import P.M95457
set_option autoImplicit false

noncomputable section
namespace w675311.C
open MvPolynomial w341306 w675311.E w675311.B Set

theorem w813606 : w725441 → v100803 → w724312 := by
  intro o ga N n d k R J _ _ _ _ _ _ G x y D w002935 w583643 w357546 m e m0 ⟨h, hh, x₀, u, w, p, t, r⟩
  obtain ⟨ρ, r₁, r₂, r₃⟩ := ga N n d k R J G x y D w002935 w583643 w357546
  obtain ⟨l₀, x0⟩ := Function.ne_iff.1 w583643.1.1
  have w507285 : ∀ (f : v288669 N k) m, homogeneousComponent m f ∈ v609327 (gen G) ↔ aeval x (homogeneousComponent m f) = 0 := fun f m => w583643.1.2 _ m (homogeneousComponent_isHomogeneous m f)
  have z : ∀ f : v288669 N k, aeval (fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X) f = 0 ↔ f ∈ v609327 (gen G) := fun f => (w792351.v665726 f).trans
    ⟨fun q => (congrArg (· ∈ v609327 (gen G)) (sum_homogeneousComponent f)).mp (sum_mem fun m _ => (w507285 f m).2 (q m)),
      fun q m => (w507285 f m).1 (((o.gen N k J G).2.1 (fun _ => d) w002935.1).2.1 f q m)⟩
  have on : w662836 (gen G) (algebraMap k R) x := (o.w689634 N d k R J G x w002935.1 w583643).1.1
  have va : ∀ f ∈ v609327 (gen G), aeval x f = 0 := (((o.sat N k _).2.2.2.1 R _ x).1.2 on).2
  obtain ⟨ι, κ, s, -, n0⟩ := w002935.2.1 R _ x on
  rw [eval₂_mul] at n0
  have ex : ∀ i, ∃ g, ∀ v, aeval x (h i v) = g * (x v.1 ^ (e + m * (n + 1)) * ρ v.2 ^ m) := fun i =>
    v511044.w382262 (M := fun a => aeval x (v015178 G a κ)) (H := fun v => aeval x (h i v)) (fun a b => r₁ a b κ) r₂ (u := (l₀, ι)) x0 (right_ne_zero_of_mul n0) fun v => by
      have := va _ ((w557516.w684590 o w002935.2.1 _).2 ((hh i v).2 (l₀, ι) κ))
      simp only [v569708, map_sub, map_mul, map_pow, aeval_X] at this
      exact this
  choose g hg using ex
  obtain ⟨a, b⟩ := v511044.v343061 (h := fun i => h i u) (fun i => (hh i u).1) (fun i => hg i u)
    (v511044.v537254 o.tov119115 w002935.2.1 (w792351.top w583643.2 x0 RatFunc.X_ne_zero RatFunc.adjoin_X) z p t (h := fun i => h i u) r)
  refine v511044.v924429 o.w641148 w357546 m0 (fun i => (r₃ m (g i)).2 fun O l c w628036 n1 q => ?_) a b
  rw [v511044.v294300 n1 e, ← hg i (l, c)]
  exact v511044.v509008 (hh i (l, c)).1 w628036 q
end w675311.C
