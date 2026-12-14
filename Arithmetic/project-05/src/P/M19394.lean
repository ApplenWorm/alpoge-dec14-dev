module

public import P.M80787
import P.M06216
import P.M63154

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace v747052
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
def w689323 (M : v747052.{u} R) (f : M.W →ₗ[R] M.W) : Prop :=
  ∃ Γ ∈ M.D (Unit ⊕ Unit), ∀ x, x ∈ Γ ↔ x (.inr ()) = f (x (.inl ()))
private theorem w693448 {f : M.W →ₗ[R] M.W} : M.w689323 f ↔ ∃ Γ, w883257.w127666 Γ f :=
  ⟨fun ⟨Γ, hΓ, h⟩ => ⟨⟨Γ, hΓ⟩, h⟩, fun ⟨Γ, h⟩ => ⟨Γ.1, Γ.2, h⟩⟩
theorem w689323.mul {f g : Module.End R M.W} (hf : M.w689323 f) (hg : M.w689323 g) : M.w689323 (f * g) := by
  obtain ⟨Γ, hΓ⟩ := w693448.1 hf
  obtain ⟨Δ, hΔ⟩ := w693448.1 hg
  exact w693448.2 ⟨_, hΓ.mul hΔ⟩
theorem w689323.add {f g : Module.End R M.W} (hf : M.w689323 f) (hg : M.w689323 g) : M.w689323 (f + g) := by
  obtain ⟨Γ, hΓ⟩ := w693448.1 hf
  obtain ⟨Δ, hΔ⟩ := w693448.1 hg
  exact w693448.2 ⟨_, hΓ.add hΔ⟩
theorem w645144 (r : R) : M.w689323 (algebraMap R (Module.End R M.W) r) :=
  w693448.2 ⟨_, w883257.w874504 r⟩
def w775052 (M : v747052.{u} R) : Subalgebra R (Module.End R M.W) where
  carrier := {f | M.w689323 f}
  mul_mem' := w689323.mul
  add_mem' := w689323.add
  algebraMap_mem' := w645144
theorem w811847 (f : M.w775052) (A : M.Sub ι) : A.1.map (LinearMap.compLeft f.1 ι) ∈ M.D ι := by
  obtain ⟨Γ, hΓ⟩ := w693448.1 f.2
  exact w883257.w238030 hΓ.w911266 A ▸ Subtype.prop _
def Sub.v945542 (f : M.w775052) (A : M.Sub ι) : M.Sub ι := ⟨A.1.map (LinearMap.compLeft f.1 ι), w811847 f A⟩
theorem w499390 (f : M.w775052) (A : M.Sub ι) : A.1.comap (LinearMap.compLeft f.1 ι) ∈ M.D ι := by
  obtain ⟨Γ, hΓ⟩ := w693448.1 f.2
  exact w883257.w275222 hΓ.w911266 A ▸ Subtype.prop _
def Sub.w884235 (f : M.w775052) (A : M.Sub ι) : M.Sub ι := ⟨A.1.comap (LinearMap.compLeft f.1 ι), w499390 f A⟩
theorem Sub.w046610 {f : M.w775052} {A : M.Sub ι} {y} :
    y ∈ (A.v945542 f).1 ↔ ∃ x ∈ A.1, (fun i => f.1 (x i)) = y := Iff.rfl
theorem Sub.w100211 {f : M.w775052} {A : M.Sub ι} {x} :
    x ∈ (A.w884235 f).1 ↔ (fun i => f.1 (x i)) ∈ A.1 := Iff.rfl
theorem Sub.w702029 (f : M.w775052) : GaloisConnection (Sub.v945542 (ι := ι) f) (Sub.w884235 f) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem Sub.w135733 (f g : M.w775052) (A : M.Sub ι) : A.v945542 (f * g) = (A.v945542 g).v945542 f :=
  Sub.ext fun _ => ⟨fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩, fun ⟨_, ⟨x, hx, e'⟩, e⟩ => ⟨x, hx, by subst e' e; rfl⟩⟩
theorem Sub.w830938 (A : M.Sub ι) : A.v945542 1 = A :=
  Sub.ext fun x => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
theorem Sub.w661116 (A : M.Sub ι) : A.v945542 0 = ⊥ := bot_unique fun _ ⟨_, _, e⟩ => e.symm
theorem Sub.w588601 (f g : M.w775052) (A : M.Sub ι) : A.v945542 (f + g) ≤ A.v945542 f ⊔ A.v945542 g := by
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.mem_sup.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
theorem Sub.w312588 (f : M.w775052) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).v945542 f = (A.v945542 f).map t := Subtype.ext <| by
  change (A.1.map _).map _ = (A.1.map _).map _
  rw [← Submodule.map_comp, ← w883257.w982592, Submodule.map_comp]
theorem Sub.w391330 (f : M.w775052) (U : M.Sub Unit) : (U.pow ι).v945542 f = (U.v945542 f).pow ι := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact Sub.v998217.2 fun i => ⟨_, Sub.v998217.1 hx i, rfl⟩
  · choose x hx e using Sub.v998217.1 hy
    exact ⟨fun i => x i (), Sub.v998217.2 hx, funext fun i => congrFun (e i) ()⟩
def w965147 (t : Matrix κ ι M.w775052) : (ι → M.W) →ₗ[R] (κ → M.W) :=
  LinearMap.pi fun k => ∑ i, (t k i).1 ∘ₗ LinearMap.proj i
theorem w442151 (t : Matrix κ ι M.w775052) (x : ι → M.W) (k : κ) : w965147 t x k = ∑ i, (t k i).1 (x i) := by
  simp [w965147]
theorem w285119 (t : Matrix κ ι M.w775052) :
    ∃ Γ ∈ M.D (ι ⊕ κ), ∀ x, x ∈ Γ ↔ (fun k => x (.inr k)) = w965147 t fun i => x (.inl i) := by
  choose Γ hΓ using fun k i => w693448.1 (t k i).2
  refine ⟨_, (w883257.w434079 Γ).2, fun x => (w883257.w947683 hΓ x).trans ?_⟩
  simp only [funext_iff, w442151]
theorem w148884 (t : Matrix κ ι M.w775052) (A : M.Sub ι) : A.1.map (w965147 t) ∈ M.D κ := by
  obtain ⟨Γ, hΓ, mem⟩ := w285119 t
  exact w883257.w238030 (G := ⟨Γ, hΓ⟩) mem A ▸ Subtype.prop _
theorem w141272 (t : Matrix κ ι M.w775052) (B : M.Sub κ) : B.1.comap (w965147 t) ∈ M.D ι := by
  obtain ⟨Γ, hΓ, mem⟩ := w285119 t
  exact w883257.w275222 (G := ⟨Γ, hΓ⟩) mem B ▸ Subtype.prop _
def Sub.w499642 (t : Matrix κ ι M.w775052) (A : M.Sub ι) : M.Sub κ := ⟨A.1.map (w965147 t), w148884 t A⟩
def Sub.w747238 (t : Matrix κ ι M.w775052) (B : M.Sub κ) : M.Sub ι := ⟨B.1.comap (w965147 t), w141272 t B⟩
def v076777 (f : M.w775052) : M.Sub (Unit ⊕ Unit) := ⟨f.2.choose, f.2.choose_spec.1⟩
theorem v714250 {f : M.w775052} {x} : x ∈ (v076777 f).1 ↔ x (.inr ()) = f.1 (x (.inl ())) := f.2.choose_spec.2 x
theorem w009068 {A B : M.Sub Unit} (h : IsCompl A B) :
    ∃ e : M.w775052, e * e = e ∧ Sub.v945542 e ⊤ = A ∧ Sub.v945542 (1 - e) ⊤ = B := by
  obtain ⟨Γ, e, hΓ, he⟩ := w883257.w381583 h
  have fix : ∀ w, (fun _ => w) ∈ A.1 → w = e w := fun w hw => (he w w).2 ⟨hw, by rw [sub_self]; exact B.1.zero_mem⟩
  have kill : ∀ w, (fun _ => w) ∈ B.1 → 0 = e w := fun w hw => (he w 0).2 ⟨A.1.zero_mem, by rwa [sub_zero]⟩
  refine ⟨⟨e, w693448.2 ⟨Γ, hΓ⟩⟩, Subtype.ext (LinearMap.ext fun w => (fix _ ((he w _).1 rfl).1).symm),
    Sub.ext fun y => ⟨?_, fun hy => ⟨y, trivial, funext fun _ => (fix _ hy).symm⟩⟩,
    Sub.ext fun y => ⟨?_, fun hy => ⟨y, trivial, funext fun _ => sub_eq_self.2 (kill _ hy).symm⟩⟩⟩
  · rintro ⟨x, -, rfl⟩
    exact ((he (x ()) _).1 rfl).1
  · rintro ⟨x, -, rfl⟩
    exact ((he (x ()) _).1 rfl).2
private theorem w122550 {e : M.w775052} (he : e * e = e) (w : M.W) : e.1 (e.1 w) = e.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val he) w
theorem w311867 {e e' : M.w775052} (he : e * e = e) (w681963 : e' * e' = e')
    (h₁ : Sub.v945542 e (⊤ : M.Sub Unit) = Sub.v945542 e' ⊤)
    (h₂ : Sub.v945542 (1 - e) (⊤ : M.Sub Unit) = Sub.v945542 (1 - e') ⊤) : e = e' := by
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  obtain ⟨a, -, ha⟩ := h₁.le (Sub.w046610.2 ⟨fun _ => w, trivial, rfl⟩)
  obtain ⟨b, -, hb⟩ := h₂.le (Sub.w046610.2 ⟨fun _ => w, trivial, rfl⟩)
  have ha : e'.1 (a ()) = e.1 w := congrFun ha ()
  have hb : b () - e'.1 (b ()) = w - e.1 w := congrFun hb ()
  have fix : e'.1 (e.1 w) = e.1 w := by rw [← ha, w122550 w681963]
  have kill : e'.1 (w - e.1 w) = 0 := by rw [← hb, map_sub, w122550 w681963, sub_self]
  rw [map_sub, fix, sub_eq_zero] at kill
  exact kill.symm
theorem w388351 {e : M.w775052} (he : e * e = e) (S : M.Sub ι) :
    S.v945542 e ≤ S ↔ S = S ⊓ Sub.v945542 e ⊤ ⊔ S ⊓ Sub.v945542 (1 - e) ⊤ := by
  constructor
  · intro h
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    have hex : (fun i => e.1 (x i)) ∈ S.1 := h ⟨x, hx, rfl⟩
    exact Submodule.mem_sup.2 ⟨_, ⟨hex, x, trivial, rfl⟩, _, ⟨S.1.sub_mem hx hex, x, trivial, rfl⟩,
      add_sub_cancel _ x⟩
  · rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨hy, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (h.le hx)
    exact Set.mem_of_eq_of_mem (funext fun i => by simp [w122550 he]) hy
private theorem Sub.w889680 (f : M.w775052ˣ) (A : M.Sub ι) : A.v945542 f.1 = A.w884235 f⁻¹.1 := by
  refine le_antisymm ((Sub.w702029 _ _ _).1 ?_) fun x hx => ⟨_, hx, funext fun i => ?_⟩
  · rw [← Sub.w135733, Units.inv_mul, Sub.w830938]
  · exact LinearMap.congr_fun (congrArg Subtype.val f.mul_inv) (x i)
private theorem Sub.w120963 (f : M.w775052) (t : Matrix κ ι R) (B : M.Sub κ) :
    (B.v663963 t).w884235 f = (B.w884235 f).v663963 t := Subtype.ext <| by
  change (B.1.comap _).comap _ = (B.1.comap _).comap _
  rw [← Submodule.comap_comp, w883257.w982592, Submodule.comap_comp]
theorem w353791 (f : M.w775052ˣ) : ∃ φ : M.Hom M, ∀ ι [Fintype ι] A, φ.app ι A = A.v945542 f.1 := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨Sub.v945542 f.1, fun _ _ => (Sub.w702029 _).l_sup⟩, fun A B => ?_⟩, ?_,
    (Sub.w702029 _).l_bot⟩, fun t A => Sub.w312588 _ t A, fun t B => ?_⟩, fun _ _ _ => rfl⟩
  · simp only [Sub.w889680]
    exact (Sub.w702029 _).u_inf
  · exact (Sub.w889680 f ⊤).trans (Sub.w702029 _).u_top
  · change (B.v663963 t).v945542 f.1 = (B.v945542 f.1).v663963 t
    simp only [Sub.w889680, Sub.w120963]
private theorem w034166 (f : M.w775052) : w883257.w127666 (v076777 f) f.1 := fun _ => v714250
private theorem w478750 (f : M.w775052) (A : M.Sub ι) : A.v945542 f = w883257.w835111 (w883257.w556059 ι (v076777 f)) A :=
  Subtype.ext (w883257.w238030 (w034166 f).w911266 A).symm
private theorem w236711 (f : M.w775052) (A : M.Sub ι) :
    A.w884235 f = w883257.w801108 (w883257.w556059 ι (v076777 f)) A :=
  Subtype.ext (w883257.w275222 (w034166 f).w911266 A).symm
theorem Hom.w389041 {N : v747052.{u} R} (φ : M.Hom N) : ∃ ψ : M.w775052 →ₐ[R] N.w775052,
    (∀ f, φ.app _ (v076777 f) = v076777 (ψ f)) ∧
    (∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.v945542 f) = (φ.app ι A).v945542 (ψ f)) ∧
    ∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.w884235 f) = (φ.app ι A).w884235 (ψ f) := by
  choose g hg using fun f : M.w775052 => (w034166 f).v987712 φ
  let ψ : M.w775052 → N.w775052 := fun f => ⟨g f, w693448.2 ⟨_, hg f⟩⟩
  have spec : ∀ {f : M.w775052} {f' : N.w775052} {Γ}, w883257.w127666 Γ f.1 → w883257.w127666 (φ.app _ Γ) f'.1 → ψ f = f' :=
    fun hΓ h => Subtype.ext ((hg _).v048687 ((w034166 _).v442004 hΓ ▸ h))
  have scalar : ∀ r, ψ (algebraMap R _ r) = algebraMap R _ r := fun r =>
    spec (w883257.w874504 r) (w883257.w974954 φ r ▸ w883257.w874504 r)
  have w555365 : ∀ f, φ.app _ (v076777 f) = v076777 (ψ f) := fun f => (hg f).v442004 (w034166 (ψ f))
  refine ⟨{ toFun := ψ
            map_one' := by simpa using scalar 1
            map_zero' := by simpa using scalar 0
            map_mul' f f' := spec ((w034166 f).mul (w034166 f'))
              (w883257.w906875 φ _ _ ▸ (hg f).mul (hg f'))
            map_add' f f' := spec ((w034166 f).add (w034166 f'))
              (w883257.w904733 φ _ _ ▸ (hg f).add (hg f'))
            commutes' := scalar }, w555365, fun f ι _ A => ?_, fun f ι _ A => ?_⟩
  · rw [w478750, w478750, w883257.w896240, w883257.w256041, w555365]
    rfl
  · rw [w236711, w236711, w883257.w629205, w883257.w256041, w555365]
    rfl
end v747052

end w357961
