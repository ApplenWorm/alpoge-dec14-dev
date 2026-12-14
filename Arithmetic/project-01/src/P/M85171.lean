import P.M17918
import P.M41528
set_option autoImplicit false

noncomputable section
namespace w675311.C
open MvPolynomial w341306 w675311.E w675311.B Set

theorem w185739 : w725441 → w474518 := by
  intro o N n d k R J _ _ _ _ _ _ G x y D w002935 w583643 _ M e s σ he h l
  obtain ⟨l₀, x0⟩ := Function.ne_iff.1 w583643.1.1
  have w507285 : ∀ (f : v288669 N k) m, homogeneousComponent m f ∈ v609327 (gen G) ↔ aeval x (homogeneousComponent m f) = 0 := fun f m => w583643.1.2 _ m (homogeneousComponent_isHomogeneous m f)
  have z : ∀ f : v288669 N k, aeval (fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X) f = 0 ↔ f ∈ v609327 (gen G) := fun f => (w792351.v665726 f).trans
    ⟨fun q => (congrArg (· ∈ v609327 (gen G)) (sum_homogeneousComponent f)).mp (sum_mem fun m _ => (w507285 f m).2 (q m)),
      fun q m => (w507285 f m).1 (((o.gen N k J G).2.1 (fun _ => d) w002935.1).2.1 f q m)⟩
  have c := o.conductor N n d 0 0 k J G w002935.1 M (RatFunc R) (fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X) (algebraMap R (RatFunc R) σ * RatFunc.X ^ s)
    (w792351.top w583643.2 x0 RatFunc.X_ne_zero RatFunc.adjoin_X) z (w792351.int x0 h)
  refine w792351.v105279 (H := w939442 (N - (n + 1)) G) (he l) (Sum.forall.2 ⟨fun a => ?_, fun a => c a.1 a.2⟩)
  rw [(z (w939442 (N - (n + 1)) G (Sum.inl a))).2 ((o.sat N k _).1 (Ideal.subset_span ⟨a, rfl⟩)), zero_mul]
  exact zero_mem _
end w675311.C
