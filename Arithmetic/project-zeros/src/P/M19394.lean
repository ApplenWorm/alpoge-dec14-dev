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
theorem w689323.mul {f g : Module.End R M.W} (hf : M.w689323 f) (hg : M.w689323 g) : M.w689323 (f * g) :=
  (w693448.1 hf).elim fun _ hΓ => (w693448.1 hg).elim fun _ hΔ => w693448.2 ⟨_, hΓ.mul hΔ⟩
theorem w689323.add {f g : Module.End R M.W} (hf : M.w689323 f) (hg : M.w689323 g) : M.w689323 (f + g) :=
  (w693448.1 hf).elim fun _ hΓ => (w693448.1 hg).elim fun _ hΔ => w693448.2 ⟨_, hΓ.add hΔ⟩
theorem w645144 (r : R) : M.w689323 (algebraMap R (Module.End R M.W) r) :=
  w693448.2 ⟨_, w883257.w874504 (M := M) r⟩
def w775052 (M : v747052.{u} R) : Subalgebra R (Module.End R M.W) where
  carrier := {f | M.w689323 f}
  mul_mem' := w689323.mul
  add_mem' := w689323.add
  algebraMap_mem' := w645144
def v076777 (f : M.w775052) : M.Sub (Unit ⊕ Unit) := ⟨f.2.choose, f.2.choose_spec.1⟩
theorem v714250 {f : M.w775052} {x} : x ∈ (v076777 f).1 ↔ x (.inr ()) = f.1 (x (.inl ())) :=
  f.2.choose_spec.2 x
private theorem w034166 (f : M.w775052) : w883257.w127666 (v076777 f) f.1 :=
  fun _ => v714250
theorem w811847 (f : M.w775052) (A : M.Sub ι) : A.1.map (LinearMap.compLeft f.1 ι) ∈ M.D ι :=
  w883257.w238030 (w034166 f).w911266 A ▸ (w883257.w835111 _ A).2
def Sub.v945542 (f : M.w775052) (A : M.Sub ι) : M.Sub ι :=
  ⟨A.1.map (LinearMap.compLeft f.1 ι), w811847 f A⟩
theorem w499390 (f : M.w775052) (A : M.Sub ι) :
    A.1.comap (LinearMap.compLeft f.1 ι) ∈ M.D ι :=
  w883257.w275222 (w034166 f).w911266 A ▸ (w883257.w801108 _ A).2
def Sub.w884235 (f : M.w775052) (A : M.Sub ι) : M.Sub ι :=
  ⟨A.1.comap (LinearMap.compLeft f.1 ι), w499390 f A⟩
theorem Sub.w046610 {f : M.w775052} {A : M.Sub ι} {y} :
    y ∈ (A.v945542 f).1 ↔ ∃ x ∈ A.1, (fun i => f.1 (x i)) = y := Iff.rfl
theorem Sub.w100211 {f : M.w775052} {A : M.Sub ι} {x} :
    x ∈ (A.w884235 f).1 ↔ (fun i => f.1 (x i)) ∈ A.1 := Iff.rfl
theorem Sub.w702029 (f : M.w775052) : GaloisConnection (Sub.v945542 (ι := ι) f) (Sub.w884235 f) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem Sub.w135733 (f g : M.w775052) (A : M.Sub ι) :
    A.v945542 (f * g) = (A.v945542 g).v945542 f :=
  Subtype.ext (Submodule.map_comp (LinearMap.compLeft g.1 ι) (LinearMap.compLeft f.1 ι) A.1)
theorem Sub.w830938 (A : M.Sub ι) : A.v945542 1 = A :=
  Subtype.ext (Submodule.map_id A.1)
theorem Sub.w661116 (A : M.Sub ι) : A.v945542 0 = ⊥ :=
  Subtype.ext (Submodule.map_zero A.1)
theorem Sub.w588601 (f g : M.w775052) (A : M.Sub ι) :
    A.v945542 (f + g) ≤ A.v945542 f ⊔ A.v945542 g := by
  rw [Sub.v186788, Sub.v836936]
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.add_mem_sup (s := LinearMap.compLeft f.1 ι x) (t := LinearMap.compLeft g.1 ι x)
    ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩
private theorem w882574 (f : M.w775052) (t : Matrix κ ι R) (x : ι → M.W) :
    v089970 M.W t (fun i => f.1 (x i)) = fun k => f.1 (v089970 M.W t x k) := by
  funext k
  simp only [w830422, map_sum, map_smul]
theorem Sub.w312588 (f : M.w775052) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).v945542 f = (A.v945542 f).map t := by
  refine Subtype.ext ?_
  simp only [Sub.v945542, Sub.map, ← Submodule.map_comp]
  exact congrArg (Submodule.map · A.1) (LinearMap.ext fun x => (w882574 f t x).symm)
theorem Sub.w391330 (f : M.w775052) (U : M.Sub Unit) :
    (U.pow ι).v945542 f = (U.v945542 f).pow ι := by
  ext y
  simp only [Sub.w046610, Sub.v998217]
  refine ⟨fun ⟨x, hx, h⟩ i => ⟨fun _ => x i, hx i, by subst h; rfl⟩, fun h => ?_⟩
  choose u hu e using h
  exact ⟨fun i => u i (), hu, funext fun i => congrFun (e i) ()⟩
def w965147 (t : Matrix κ ι M.w775052) : (ι → M.W) →ₗ[R] (κ → M.W) :=
  LinearMap.pi fun k => ∑ i, (t k i).1 ∘ₗ LinearMap.proj i
theorem w442151 (t : Matrix κ ι M.w775052) (x : ι → M.W) (k : κ) :
    w965147 t x k = ∑ i, (t k i).1 (x i) := by
  simp [w965147, LinearMap.sum_apply]
theorem w285119 (t : Matrix κ ι M.w775052) :
    ∃ Γ ∈ M.D (ι ⊕ κ), ∀ x, x ∈ Γ ↔ (fun k => x (.inr k)) = w965147 t fun i => x (.inl i) :=
  ⟨_, (w883257.w434079 fun k i => v076777 (t k i)).2, fun x => by
    simp only [w883257.w947683 fun k i => w034166 (t k i), funext_iff, w442151]⟩
theorem w148884 (t : Matrix κ ι M.w775052) (A : M.Sub ι) : A.1.map (w965147 t) ∈ M.D κ := by
  obtain ⟨Γ, hΓ, h⟩ := w285119 t
  exact w883257.w238030 (G := ⟨Γ, hΓ⟩) h A ▸ (w883257.w835111 _ A).2
theorem w141272 (t : Matrix κ ι M.w775052) (B : M.Sub κ) :
    B.1.comap (w965147 t) ∈ M.D ι := by
  obtain ⟨Γ, hΓ, h⟩ := w285119 t
  exact w883257.w275222 (G := ⟨Γ, hΓ⟩) h B ▸ (w883257.w801108 _ B).2
def Sub.w499642 (t : Matrix κ ι M.w775052) (A : M.Sub ι) : M.Sub κ :=
  ⟨A.1.map (w965147 t), w148884 t A⟩
def Sub.w747238 (t : Matrix κ ι M.w775052) (B : M.Sub κ) : M.Sub ι :=
  ⟨B.1.comap (w965147 t), w141272 t B⟩
theorem w009068 {A B : M.Sub Unit} (h : IsCompl A B) :
    ∃ e : M.w775052, e * e = e ∧ Sub.v945542 e ⊤ = A ∧ Sub.v945542 (1 - e) ⊤ = B := by
  obtain ⟨Γ, e, hΓ, he⟩ := w883257.w381583 h
  have hA : ∀ w, (fun _ : Unit => e w) ∈ A.1 := fun w => ((he w _).1 rfl).1
  have w729448 : ∀ a, (fun _ : Unit => a) ∈ A.1 → e a = a := fun a ha =>
    ((he a a).2 ⟨ha, by rw [sub_self]; exact B.1.zero_mem⟩).symm
  refine ⟨⟨e, w693448.2 ⟨Γ, hΓ⟩⟩, Subtype.ext (LinearMap.ext fun w => w729448 _ (hA w)), ?_, ?_⟩
  · ext x
    exact ⟨fun ⟨y, _, hy⟩ => hy ▸ hA (y ()), fun hx => ⟨x, by simp, funext fun i => w729448 _ hx⟩⟩
  · ext x
    exact ⟨fun ⟨y, _, hy⟩ => hy ▸ ((he (y ()) _).1 rfl).2, fun hx => ⟨x, by simp, funext fun i =>
      sub_eq_self.2 ((he _ 0).2 ⟨A.1.zero_mem, by rw [sub_zero]; exact hx⟩).symm⟩⟩
private theorem w122550 {e : M.w775052} (he : e * e = e) (w : M.W) : e.1 (e.1 w) = e.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val he) w
private theorem v688444 {g : M.w775052} {w : M.W} :
    (fun _ : Unit => w) ∈ (Sub.v945542 g (⊤ : M.Sub Unit)).1 ↔ ∃ u, g.1 u = w :=
  ⟨fun ⟨x, _, hx⟩ => ⟨x (), congrFun hx ()⟩,
    fun ⟨u, hu⟩ => ⟨fun _ => u, by simp, funext fun _ => hu⟩⟩
theorem w311867 {e e' : M.w775052} (he : e * e = e) (w681963 : e' * e' = e')
    (h₁ : Sub.v945542 e (⊤ : M.Sub Unit) = Sub.v945542 e' ⊤)
    (h₂ : Sub.v945542 (1 - e) (⊤ : M.Sub Unit) = Sub.v945542 (1 - e') ⊤) : e = e' := by
  have k : ∀ {g g' : M.w775052}, g' * g' = g' → Sub.v945542 g (⊤ : M.Sub Unit) = Sub.v945542 g' ⊤ →
      g' * g = g := fun {g g'} hg' h => Subtype.ext <| LinearMap.ext fun w => by
    obtain ⟨u, hu⟩ := v688444.1 (h ▸ (v688444 (g := g)).2 ⟨w, rfl⟩)
    show g'.1 (g.1 w) = g.1 w
    rw [← hu, w122550 hg']
  have h₃ := k (IsIdempotentElem.one_sub w681963) h₂
  simpa [mul_sub, sub_mul, k w681963 h₁] using h₃.symm
theorem w388351 {e : M.w775052} (he : e * e = e) (S : M.Sub ι) :
    S.v945542 e ≤ S ↔ S = S ⊓ Sub.v945542 e ⊤ ⊔ S ⊓ Sub.v945542 (1 - e) ⊤ := by
  refine ⟨fun hS => ?_, fun hS => Sub.v186788.2 ?_⟩
  · refine le_antisymm (Sub.v186788.2 fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    have hex : LinearMap.compLeft e.1 ι x ∈ S.1 := Sub.v186788.1 hS ⟨x, hx, rfl⟩
    rw [Sub.v836936, show x = LinearMap.compLeft e.1 ι x + (x - LinearMap.compLeft e.1 ι x) by abel]
    exact Submodule.add_mem_sup ⟨hex, x, by simp, rfl⟩ ⟨S.1.sub_mem hx hex, x, by simp, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hS, Sub.v836936] at hx
    obtain ⟨_, ⟨haS, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
    refine (congrArg (· ∈ S.1) (funext fun i => ?_ : _ = LinearMap.compLeft e.1 ι y)).mpr haS
    simp [w122550 he]
private theorem Sub.w889680 (f : M.w775052ˣ) (A : M.Sub ι) :
    A.v945542 f.1 = A.w884235 f⁻¹.1 := by
  refine le_antisymm ((Sub.w702029 _).le_iff_le.1 ?_) ?_
  · rw [← Sub.w135733, Units.inv_mul, Sub.w830938]
  · have h := (Sub.w702029 f.1).monotone_l ((Sub.w702029 (f⁻¹).1).l_u_le A)
    rwa [← Sub.w135733, Units.mul_inv, Sub.w830938] at h
theorem w353791 (f : M.w775052ˣ) :
    ∃ φ : M.Hom M, ∀ ι [Fintype ι] A, φ.app ι A = A.v945542 f.1 :=
  ⟨{ app := fun ι _ =>
      { toFun := fun A => A.v945542 f.1
        map_sup' := fun A B => (Sub.w702029 f.1).l_sup
        map_inf' := fun A B => by simpa only [Sub.w889680] using (Sub.w702029 (f⁻¹).1).u_inf
        map_top' := by simpa only [Sub.w889680] using (Sub.w702029 (f⁻¹).1).u_top
        map_bot' := (Sub.w702029 f.1).l_bot }
     w169061 := fun t A => Sub.w312588 f.1 t A
     w884161 := fun t B => by
       show (B.v663963 t).v945542 f.1 = (B.v945542 f.1).v663963 t
       ext x
       simp only [Sub.w889680, Sub.w100211, Sub.v205885, w882574] },
    fun _ _ _ => rfl⟩
private theorem w478750 (f : M.w775052) (A : M.Sub ι) :
    A.v945542 f = w883257.w835111 (w883257.w556059 ι (v076777 f)) A :=
  Subtype.ext (w883257.w238030 (w034166 f).w911266 A).symm
private theorem w236711 (f : M.w775052) (A : M.Sub ι) :
    A.w884235 f = w883257.w801108 (w883257.w556059 ι (v076777 f)) A :=
  Subtype.ext (w883257.w275222 (w034166 f).w911266 A).symm
theorem Hom.w389041 {N : v747052.{u} R} (φ : M.Hom N) : ∃ ψ : M.w775052 →ₐ[R] N.w775052,
    (∀ f, φ.app _ (v076777 f) = v076777 (ψ f)) ∧
    (∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.v945542 f) = (φ.app ι A).v945542 (ψ f)) ∧
    ∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.w884235 f) = (φ.app ι A).w884235 (ψ f) := by
  have ex : ∀ f : M.w775052, ∃ g : N.w775052, w883257.w127666 (φ.app _ (v076777 f)) g.1 :=
    fun f => let ⟨g, hg⟩ := (w034166 f).v987712 φ; ⟨⟨g, w693448.2 ⟨_, hg⟩⟩, hg⟩
  choose ψ hψ using ex
  have key : ∀ f g {Γ}, w883257.w127666 Γ (f : M.w775052).1 →
      w883257.w127666 (φ.app _ Γ) (g : N.w775052).1 → ψ f = g := fun f g _ h hg =>
    Subtype.ext ((hψ f).v048687 ((w034166 f).v442004 h ▸ hg))
  have hcomm : ∀ r, ψ (algebraMap R M.w775052 r) = algebraMap R N.w775052 r := fun r =>
    key _ _ (w883257.w874504 r)
      (w883257.w974954 φ r ▸ w883257.w874504 r)
  have hg : ∀ f, φ.app _ (v076777 f) = v076777 (ψ f) := fun f => (hψ f).v442004 (w034166 (ψ f))
  refine ⟨{ toFun := ψ
            map_one' := by simpa using hcomm 1
            map_mul' f g := key _ _ ((w034166 f).mul (w034166 g))
              (w883257.w906875 φ _ _ ▸ (hψ f).mul (hψ g))
            map_zero' := by simpa using hcomm 0
            map_add' f g := key _ _ ((w034166 f).add (w034166 g))
              (w883257.w904733 φ _ _ ▸ (hψ f).add (hψ g))
            commutes' := hcomm }, hg, fun f ι _ A => ?_, fun f ι _ A => ?_⟩ <;>
  simp only [w478750, w236711, w883257.w896240, w883257.w629205,
    w883257.w256041, hg] <;> rfl
end v747052

end w357961
