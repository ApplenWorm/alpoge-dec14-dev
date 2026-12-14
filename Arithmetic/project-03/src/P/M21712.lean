module

public import P.M91773
import P.M52100
import P.M97063

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

namespace v556251

structure w696799 (T : v556251) (Γ : Type) [Group Γ] where
  app : Γ → ∀ {ι : Type} [Fintype ι], T.Sub ι → T.Sub ι
  mem : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, app g S ∈ T.C ι
  one : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, app 1 S = S
  mul : ∀ g h {ι} [Fintype ι], ∀ S ∈ T.C ι, app (g * h) S = app g (app h S)
  rel : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, T.rel (app g S) (app g S') = T.rel S S'
  o : ∀ g ι [Fintype ι], app g (T.o.pow ι) = T.o.pow ι
  sup : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, app g (S ⊔ S') = app g S ⊔ app g S'
  map : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, app g (S.map t) = (app g S).map t
  w088030 : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S ⊓ B.v663963 t) = app g S ⊓ (app g B).v663963 t
  w530411 : ∀ g {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S.w530411 B) = (app g S).w530411 (app g B)
  w857491 : ∀ g t {ι} [Fintype ι], ∀ S ∈ T.C ι, app g (T.w857491 t S) = T.w857491 t (app g S)

namespace w696799
variable {T : v556251} {Γ : Type} [Group Γ] (a : T.w696799 Γ) {ι κ : Type} [Fintype ι] [Fintype κ]
  {S S' : T.Sub ι}
theorem v392018 (g : Γ) (hS : S ∈ T.C ι) : a.app g⁻¹ (a.app g S) = S := by
  rw [← a.mul _ _ S hS, inv_mul_cancel, a.one S hS]
theorem v886177 (g : Γ) (hS : S ∈ T.C ι) : a.app g (a.app g⁻¹ S) = S := by
  rw [← a.mul _ _ S hS, mul_inv_cancel, a.one S hS]
theorem v171196 (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g S ≤ a.app g S' ↔ S ≤ S' :=
  ⟨fun h => T.strict (a.rel g S hS S' hS' ▸ T.w644840 h),
    fun h => T.strict ((a.rel g S hS S' hS').trans (T.w644840 h))⟩
theorem v467638 (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g (S ⊓ S') = a.app g S ⊓ a.app g S' := by
  classical
  simpa only [v747052.Sub.w814341] using a.w088030 g 1 S hS S' hS'
theorem v906890 (g : Γ) : a.app g (⊥ : T.Sub ι) = ⊥ := by
  simpa only [v747052.Sub.w679744] using a.map g (0 : Matrix ι ι ℤ) ⊥ (T.bot_mem' ι)
theorem w123420 (g : Γ) (hS : S ∈ T.C ι) : T.rel (T.o.pow ι) (a.app g S) = T.rel (T.o.pow ι) S := by
  rw [← a.rel g _ w909028 S hS, a.o]
theorem w802864 (g : Γ) (hS : S ∈ T.C ι) : T.rel (a.app g S) (T.o.pow ι) = T.rel S (T.o.pow ι) := by
  rw [← a.rel g S hS _ w909028, a.o]
theorem w863430 (g : Γ) (hS : S ∈ T.L ι) : a.app g S ∈ T.L ι := by
  have hC := T.w455080 ι hS
  rw [w440715 (a.mem g S hC), a.w123420 g hC]
  exact (T.fin S hS).2
theorem w907786 (g : Γ) (hS : S ∈ T.L ι) : T.tow738040.w907786 (a.app g S) = T.tow738040.w907786 S := by
  rw [w738040.w907786, w738040.w907786, a.w123420 g (T.w455080 ι hS), a.w802864 g (T.w455080 ι hS)]
theorem w103770 (g : Γ) (t : ℝ) : a.app g (T.w857491 t (T.o.pow ι)) = T.w857491 t (T.o.pow ι) := by rw [a.w857491 g t _ w909028, a.o]
theorem v451400 (g : Γ) (h : T.v229830 S) : T.v229830 (a.app g S) ∧ T.v857391 (a.app g S) = T.v857391 S := by
  refine ⟨⟨a.mem g S h.1, ?_, fun t ht => ?_⟩, ?_⟩
  · rw [← a.o g ι]
    exact (a.v171196 g h.1 w909028).2 h.2.1
  · rw [← a.w103770 g t, ← a.v467638 g h.1 (T.w647272 t _ w909028), h.2.2 t ht, a.w857491 g t S h.1]
  · rw [v857391, v857391, ← a.rel g S h.1 _ (T.w647272 1 _ w909028), a.w103770]
private theorem w048285 (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.v609327 (a.app g S) ≤ a.app g (T.v609327 S) :=
  let ⟨p, le, _⟩ := w253585 hS ho
  w309285 (a.mem g S hS) (a.v451400 g p).1 ((a.v171196 g hS p.1).2 le)
theorem v609327 (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g (T.v609327 S) = T.v609327 (a.app g S) := by
  have ho' : a.app g S ≤ T.o.pow ι := a.o g ι ▸ (a.v171196 g hS w909028).2 ho
  have mem := (w253585 (a.mem g S hS) ho').1.1
  have back := a.w048285 g⁻¹ (a.mem g S hS) ho'
  rw [a.v392018 g hS, ← a.v171196 g (w253585 hS ho).1.1 (a.mem _ _ mem), a.v886177 g mem] at back
  exact le_antisymm back (a.w048285 g hS ho)
theorem w024594 (g : Γ) {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.w622294 s S) :
    T.w622294 (a.app g '' s) (a.app g S) := by
  refine ⟨a.mem g S h.1, Set.forall_mem_image.2 fun A hA => (a.v171196 g h.1 (hs A hA)).2 (h.2.1 A hA),
    fun B hB low => ?_⟩
  have hB' := a.mem g⁻¹ B hB
  rw [← a.v886177 g hB, a.v171196 g hB' h.1]
  refine h.2.2 _ hB' fun A hA => (a.v171196 g hB' (hs A hA)).1 ?_
  rw [a.v886177 g hB]
  exact low _ ⟨A, hA, rfl⟩

def w694300 (g : Γ) (A : T.L Unit) : T.L Unit := ⟨a.app g A.1, a.w863430 g A.2⟩
theorem w489403 (g : Γ) (A B : T.L Unit) : a.w694300 g (A ⊓ B) = a.w694300 g A ⊓ a.w694300 g B :=
  Subtype.ext (a.v467638 g (T.w455080 _ A.2) (T.w455080 _ B.2))
theorem w692111 (g : Γ) (A : T.L Unit) : val (a.w694300 g A) = val A := a.w907786 g A.2
theorem w692537 (g : Γ) (s : ℝ) (A : T.L Unit) : a.w694300 g (w529494.shift s A) = w529494.shift s (a.w694300 g A) := by
  have e : ∀ B : T.L Unit, (w529494.shift s B).1 = T.w857491 (-s) B.1 := fun B => by rw [T.w056433, neg_neg]; rfl
  exact Subtype.ext ((congrArg (a.app g) (e A)).trans ((a.w857491 g _ _ (T.w455080 _ A.2)).trans (e (a.w694300 g A)).symm))
theorem w418826 (g : Γ) : a.w694300 g w529494.base = w529494.base := Subtype.ext (a.o g Unit)
theorem w950944 (g : Γ) (n : T.X) (s : ℝ) (hs : 0 ≤ s) :
    a.w694300 g n.pt ≤ w529494.shift s (a.w694300 g n.pt) :=
  (v887503.v196279 _ (a.w489403 g) (a.w692111 g) (a.w692537 g) (a.w418826 g) n).chain s hs
theorem w920930 (g : Γ) (n : T.X) : IntegrableOn
    (fun r => w919496.rel (a.w694300 g n.pt) (w529494.shift r w529494.base)) (Set.Ioi 0) :=
  (v887503.v196279 _ (a.w489403 g) (a.w692111 g) (a.w692537 g) (a.w418826 g) n).w342715
theorem w234837 (g : Γ) (n : T.X) : IntegrableOn
    (fun r => w919496.rel w529494.base (w529494.shift r (a.w694300 g n.pt))) (Set.Ioi 0) :=
  (v887503.v196279 _ (a.w489403 g) (a.w692111 g) (a.w692537 g) (a.w418826 g) n).w217880
def w640331 (g : Γ) (n : T.X) : T.X := ⟨a.w694300 g n.pt, a.w950944 g n, a.w920930 g n, a.w234837 g n⟩
theorem w892693 (n : T.X) : a.w640331 1 n = n := v887503.ext (Subtype.ext (a.one _ (T.w455080 _ n.pt.2)))
theorem w726893 (g h : Γ) (n : T.X) : a.w640331 (g * h) n = a.w640331 g (a.w640331 h n) :=
  v887503.ext (Subtype.ext (a.mul g h _ (T.w455080 _ n.pt.2)))
theorem w733720 (g : Γ) : Isometry (a.w640331 g) :=
  v887503.w262785 _ (a.w489403 g) (a.w692111 g) (a.w692537 g) (a.w418826 g)
theorem w823544 (g : Γ) : a.w640331 g v887503.o = v887503.o := v887503.ext (a.w418826 g)
def v670625 : MulAction Γ T.X where
  smul := a.w640331
  one_smul := a.w892693
  mul_smul := a.w726893
theorem w475469 : ∃ mv : Γ →* (T.X ≃ᵢ T.X), ∀ g n, mv g n = a.w640331 g n := by
  let e : Γ → (T.X ≃ᵢ T.X) := fun g =>
    { toFun := a.w640331 g
      invFun := a.w640331 g⁻¹
      left_inv := fun n => by rw [← w726893, inv_mul_cancel, w892693]
      right_inv := fun n => by rw [← w726893, mul_inv_cancel, w892693]
      isometry_toFun := a.w733720 g }
  exact ⟨MonoidHom.mk' e fun g h => IsometryEquiv.ext (a.w726893 g h), fun _ _ => rfl⟩
end w696799

theorem w677320 (T : v556251) {A : Type} (U : A → T.Sub Unit) (gen : T.tow738040.v893965 U)
    {Γ : Type} [Group Γ] (ψ : Γ → A → A) (one : ∀ α, U (ψ 1 α) = U α)
    (mul : ∀ g h α, U (ψ (g * h) α) = U (ψ g (ψ h α)))
    (w907786 : ∀ g {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (α : κ → A), w446596 v →
      T.tow738040.w907786 (v747052.Sub.v814383 v fun i => U (ψ g (α i))) = T.tow738040.w907786 (v747052.Sub.v814383 v fun i => U (α i)))
    (base : ∃ α, U α = T.o ∧ ∀ g, U (ψ g α) = T.o)
    (shift : ∀ t α, ∃ α', U α' = T.w857491 t (U α) ∧ ∀ g, U (ψ g α') = T.w857491 t (U (ψ g α))) :
    ∃ a : T.w696799 Γ, ∀ g α, a.app g (U α) = U (ψ g α) := by
  have c : ∀ g, w774696.v818345 U (U ∘ ψ g) := fun g =>
    { gen := gen
      mem := fun α => gen.1 _
      isom := fun ι _ e e' => by
        simpa only [ENNReal.coe_one, one_mul] using (w801853.w819844 T.tow738040 T.tow738040 U (U ∘ ψ g) gen.1
          (fun α => gen.1 _) 1 (fun v α w573381 => by rw [NNReal.coe_one, one_mul]; exact w907786 g v α w573381) e e').2
      base := base.imp fun _ h => ⟨h.1, h.2 g⟩
      shift := fun t α => (shift t α).imp fun _ h => ⟨h.1, h.2 g⟩ }
  have w064511 : ∀ {ι : Type} [Fintype ι] {S : T.Sub ι}, S ∈ T.C ι → w774696.w003027 U (U ∘ ψ 1) S S := fun hS => by
    rw [show U ∘ ψ 1 = U from funext one]
    exact .v419109 gen hS
  have w726165 : ∀ g h {ι : Type} [Fintype ι] {S S' S'' : T.Sub ι}, w774696.w003027 U (U ∘ ψ h) S S' →
      w774696.w003027 U (U ∘ ψ g) S' S'' → w774696.w003027 U (U ∘ ψ (g * h)) S S'' := fun g h _ _ _ _ _ h₁ h₂ => by
    rw [show U ∘ ψ (g * h) = (U ∘ ψ g) ∘ ψ h from funext (mul g h)]
    exact (c g).w028059 h₁ h₂
  have w069986 : ∀ g {ι : Type} [Fintype ι], ∀ S' ∈ T.C ι, ∃ S, w774696.w003027 U (U ∘ ψ g) S S' := fun g _ _ S' hS' => by
    have h₁ := (c g⁻¹).w076207 hS'
    have h₂ := (c g).w076207 h₁.right
    have h := w726165 g g⁻¹ h₁ h₂
    rw [mul_inv_cancel] at h
    exact ⟨_, (c 1).v633342 h (w064511 hS') ▸ h₂⟩
  exact ⟨{
    app := fun g => (c g).v987712
    mem := fun g _ _ _ hS => ((c g).w076207 hS).right
    one := fun _ hS => (c 1).v866769 (w064511 hS)
    mul := fun g h _ _ _ hS =>
      (c _).v866769 (w726165 g h ((c h).w076207 hS) ((c g).w076207 ((c h).w076207 hS).right))
    rel := fun g _ _ _ hS _ hS' => (c g).v557380 ((c g).w076207 hS) ((c g).w076207 hS')
    o := fun g _ _ => (c g).v866769 (c g).w239380
    sup := fun g _ _ _ hS _ hS' => (c g).v866769 (((c g).w076207 hS).v479243 ((c g).w076207 hS'))
    map := fun g _ _ _ _ t _ hS => (c g).v866769 ((c g).w994763 t ((c g).w076207 hS))
    w088030 := fun g _ _ _ _ t _ hS _ hB =>
      (c g).v866769 ((c g).w747291 (w069986 g) t ((c g).w076207 hS) ((c g).w076207 hB))
    w530411 := fun g _ _ _ _ _ hS _ hB => (c g).v866769 (((c g).w076207 hS).w530411 ((c g).w076207 hB))
    w857491 := fun g t _ _ _ hS => (c g).v866769 ((c g).w982153 t ((c g).w076207 hS)) },
    fun g α => (c g).v866769 ((c g).w597345 α)⟩
end v556251

end w357961
