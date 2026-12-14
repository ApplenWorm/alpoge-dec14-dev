import P.M62199
import P.M76751

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff ComplexOrder

namespace w675311.w776185
namespace w344450
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : w451715 n V) {f g : E n → V} {y : E n}
theorem w631555 (h : DifferentiableAt ℝ f y) (h' : DifferentiableAt ℝ g y) : G.w544493 (f + g) y = G.w544493 f y + G.w544493 g y := by
  have a : ∀ j, w044465 j (f + g) y = w044465 j f y + w044465 j g y ∧ v024928 j (f + g) y = v024928 j f y + v024928 j g y := fun j => by
    simp only [w044465, v024928, fderiv_add h h', ContinuousLinearMap.add_apply]
    constructor <;> module
  simp only [w451715.w544493, w451715.w323049, w451715.w317159, (a _).1, (a _).2, map_add, Finset.sum_add_distrib]
  abel
theorem w101358 (c : ℂ) (h : DifferentiableAt ℝ f y) : G.w544493 (c • f) y = c • G.w544493 f y := by
  have a : ∀ j, w044465 j (c • f) y = c • w044465 j f y ∧ v024928 j (c • f) y = c • v024928 j f y := fun j => by
    simp only [w044465, v024928, fderiv_const_smul h c, ContinuousLinearMap.smul_apply]
    constructor <;> module
  simp only [w451715.w544493, w451715.w323049, w451715.w317159, (a _).1, (a _).2, map_smul, smul_add, Finset.smul_sum]
end w344450

theorem w572181 : v285448 → w047460 → w016441 := by
  intro K w907786 n V _ _ _ G Z
  obtain ⟨μ, hμ⟩ := w907786 n Z
  have := hμ.1
  have := hμ.2.1
  obtain ⟨-, r2, w080042, -⟩ := K.D2 n V G Z
  obtain ⟨-, t2, -, w748634, -⟩ := K.w033410 n V G Z
  have sc : ∀ x : Z.M, w091285 (chartAt (E n) x) := fun x => ((K.D1 n Z).1 _ (Z.w499379 x)).1
  have w942729 : ∀ u : Z.M → V, w789560 (G.rep u) ↔ ∀ x, ContDiffAt ℝ ∞ (G.rep u (chartAt (E n) x)) (chartAt (E n) x x) := fun u =>
    ⟨fun h x => ((w080042 u h).2 _ (sc x) _ (mem_chart_target _ x)).1, fun h => r2 u fun x => ⟨_, sc x, mem_chart_source _ x, h x⟩⟩
  have w425014 : ∀ (u v : Z.M → V) c, G.rep (u + v) c = G.rep u c + G.rep v c := fun u v c => funext fun y => map_add (G.Γ (toP c y)) _ _
  have w398963 : ∀ (a : ℂ) (u : Z.M → V) c, G.rep (a • u) c = a • G.rep u c := fun a u c => funext fun y => map_smul (G.Γ (toP c y)) _ _
  let W : Submodule ℂ (Z.M → V) :=
    { carrier := {u | w789560 (G.rep u)}
      add_mem' := fun {u v} p q => (w942729 _).2 fun x => by rw [w425014]; exact ((w942729 u).1 p x).add ((w942729 v).1 q x)
      zero_mem' := (w942729 _).2 fun x => contDiffAt_const.congr_of_eventuallyEq (.of_forall fun y => map_zero (G.Γ (toP _ y)))
      smul_mem' := fun a u p => (w942729 _).2 fun x => by rw [w398963]; exact ((w942729 u).1 p x).const_smul a }
  have w309973 : ∀ (u : W) x, DifferentiableAt ℝ (G.rep u.1 (chartAt (E n) x)) (chartAt (E n) x x) := fun u x =>
    ((w942729 _).1 u.2 x).differentiableAt (by simp)
  let d : W →ₗ[ℂ] W :=
    { toFun := fun u => ⟨G.w069117 u.1, (w080042 _ u.2).1⟩
      map_add' := fun u v => Subtype.ext (funext fun x => (congrArg (G.w544493 · _) (w425014 u.1 v.1 _)).trans (w344450.w631555 G (w309973 u x) (w309973 v x)))
      map_smul' := fun a u => Subtype.ext (funext fun x => (congrArg (G.w544493 · _) (w398963 a u.1 _)).trans (w344450.w101358 G a (w309973 u x))) }
  have sg : ∀ u : Z.M → V, w789560 (G.rep u) → w789560 (G.rep fun x => G.σ (Z.g x) (u x)) := fun u p => (w942729 _).2 fun x =>
    (w344450.v987712 (((t2 _ (sc x) _ (mem_chart_target _ x)).1 _).1 (w748634 (fun x => G.σ (Z.g x)) (by simp))) ((w942729 u).1 p x)).congr_of_eventuallyEq
      (eventually_of_mem (chart_target_mem_nhds _ x) fun y m => ((t2 _ (sc x) y m).1 fun x => G.σ (Z.g x)).2.1 u)
  have dt : ∀ x, ∃ r : ℝ, 0 < r ∧ (Z.g x).det = r := fun x =>
    ⟨_, (Complex.pos_iff.1 (Z.pos x).det_pos).1, Complex.ext rfl (Complex.pos_iff.1 (Z.pos x).det_pos).2.symm⟩
  obtain ⟨S, _, _, e, he⟩ := w344450.ex μ W (fun x u v => G.q u (G.σ (Z.g x) v) / (Z.g x).det) (fun x u u' v => by simp [add_div])
    (fun x c u v => by simp [mul_div_assoc]) (fun x u v => by
      obtain ⟨r, -, q⟩ := dt x
      rw [map_div₀, G.w219955, (K.w557516 n V G _ (Z.pos x)).2.1, q, Complex.conj_ofReal]) (fun x u u0 => by
      obtain ⟨r, w575353, q⟩ := dt x
      rw [q, Complex.div_ofReal_re]
      exact div_pos ((K.w557516 n V G _ (Z.pos x)).2.2.1 u u0) w575353) fun s p s' p' => ((K.w788566 n V G Z).1 s _ p (sg s' p')).1
  exact ⟨{ μ := μ, w907786 := hμ, S := S, ι := W.subtype ∘ₗ e.toLinearMap, inj := Subtype.val_injective.comp e.injective
           range := fun u => ⟨fun ⟨s, q⟩ => q ▸ (e s).2, fun p => ⟨e.symm ⟨u, p⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
           inner := he, d := e.symm.toLinearMap ∘ₗ d ∘ₗ e.toLinearMap
           d_eq := fun s => congrArg Subtype.val (e.apply_symm_apply (d (e s))) }⟩

end w675311.w776185
