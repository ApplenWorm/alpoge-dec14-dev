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
  rw [← a.mul g⁻¹ g S hS, inv_mul_cancel, a.one S hS]
theorem v886177 (g : Γ) (hS : S ∈ T.C ι) : a.app g (a.app g⁻¹ S) = S := by
  rw [← a.mul g g⁻¹ S hS, mul_inv_cancel, a.one S hS]
theorem v171196 (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g S ≤ a.app g S' ↔ S ≤ S' := by
  constructor <;> intro h <;> apply T.strict
  · rw [← a.rel g S hS S' hS']; exact T.w644840 h
  · rw [a.rel g S hS S' hS']; exact T.w644840 h
private theorem w242722 (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    S ≤ a.app g S' ↔ a.app g⁻¹ S ≤ S' := by
  rw [← a.v171196 g (a.mem _ _ hS) hS', a.v886177 g hS]
theorem v467638 (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g (S ⊓ S') = a.app g S ⊓ a.app g S' := by
  have hI := (T.C ι).inf_mem hS hS'
  have w513829 := (T.C ι).inf_mem (a.mem g S hS) (a.mem g S' hS')
  refine le_antisymm (le_inf ((a.v171196 g hI hS).2 inf_le_left) ((a.v171196 g hI hS').2 inf_le_right)) ?_
  rw [a.w242722 g w513829 hI]
  exact le_inf ((a.w242722 g w513829 hS).1 inf_le_left) ((a.w242722 g w513829 hS').1 inf_le_right)
theorem v906890 (g : Γ) : a.app g (⊥ : T.Sub ι) = ⊥ := by
  have h := T.bot_mem' ι
  exact le_bot_iff.1 (((a.v171196 g h (a.mem _ _ h)).2 bot_le).trans_eq (a.v886177 g h))
theorem w123420 (g : Γ) (hS : S ∈ T.C ι) : T.rel (T.o.pow ι) (a.app g S) = T.rel (T.o.pow ι) S := by
  rw [← a.rel g _ w909028 S hS, a.o]
theorem w802864 (g : Γ) (hS : S ∈ T.C ι) : T.rel (a.app g S) (T.o.pow ι) = T.rel S (T.o.pow ι) := by
  rw [← a.rel g S hS _ w909028, a.o]
theorem w863430 (g : Γ) (hS : S ∈ T.L ι) : a.app g S ∈ T.L ι := by
  have hC := T.w455080 ι hS
  rw [w440715 (a.mem g S hC), a.w123420 g hC]
  exact (w440715 hC).1 hS
theorem w907786 (g : Γ) (hS : S ∈ T.L ι) : T.tow738040.w907786 (a.app g S) = T.tow738040.w907786 S := by
  rw [w738040.w907786, w738040.w907786, a.w123420 g (T.w455080 ι hS), a.w802864 g (T.w455080 ι hS)]
theorem w103770 (g : Γ) (t : ℝ) : a.app g (T.w857491 t (T.o.pow ι)) = T.w857491 t (T.o.pow ι) := by
  rw [a.w857491 g t _ w909028, a.o]
theorem v451400 (g : Γ) (h : T.v229830 S) : T.v229830 (a.app g S) ∧ T.v857391 (a.app g S) = T.v857391 S := by
  obtain ⟨hS, ho, hw⟩ := h
  have hp : ∀ t, T.w857491 t (T.o.pow ι) ∈ T.C ι := fun t => T.w647272 t _ w909028
  refine ⟨⟨a.mem g S hS, ((a.v171196 g hS w909028).2 ho).trans (a.o g ι).le, fun t ht => ?_⟩, ?_⟩
  · rw [← a.w103770 g t, ← a.v467638 g hS (hp t), hw t ht, a.w857491 g t S hS]
  · rw [v556251.v857391, v556251.v857391, ← a.rel g S hS _ (hp 1), a.w103770]
private theorem w048285 (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.v609327 (a.app g S) ≤ a.app g (T.v609327 S) := by
  obtain ⟨hp, hle, -⟩ := w253585 hS ho
  exact w309285 (a.mem g S hS) (a.v451400 g hp).1 ((a.v171196 g hS hp.1).2 hle)
theorem v609327 (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g (T.v609327 S) = T.v609327 (a.app g S) := by
  have hS' := a.mem g S hS
  have ho' : a.app g S ≤ T.o.pow ι := ((a.v171196 g hS w909028).2 ho).trans (a.o g ι).le
  have hp := (w253585 hS' ho').1.1
  have key := a.w048285 g⁻¹ hS' ho'
  rw [a.v392018 g hS] at key
  refine le_antisymm ?_ (a.w048285 g hS ho)
  rw [← a.v886177 g hp, a.v171196 g (w253585 hS ho).1.1 (a.mem _ _ hp)]
  exact key
theorem w024594 (g : Γ) {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.w622294 s S) :
    T.w622294 (a.app g '' s) (a.app g S) := by
  obtain ⟨hS, low, w887940⟩ := h
  refine ⟨a.mem g S hS, ?_, fun B hB hB' => ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact (a.v171196 g hS (hs A hA)).2 (low A hA)
  · rw [a.w242722 g hB hS]
    exact w887940 _ (a.mem _ _ hB) fun A hA => (a.w242722 g hB (hs A hA)).1 (hB' _ ⟨A, hA, rfl⟩)

def w694300 (g : Γ) (A : T.L Unit) : T.L Unit := ⟨a.app g A.1, a.w863430 g A.2⟩
theorem w489403 (g : Γ) (A B : T.L Unit) : a.w694300 g (A ⊓ B) = a.w694300 g A ⊓ a.w694300 g B :=
  Subtype.ext (a.v467638 g (T.w455080 _ A.2) (T.w455080 _ B.2))
theorem w692111 (g : Γ) (A : T.L Unit) : val (a.w694300 g A) = val A := a.w907786 g A.2
private theorem w013464 (s : ℝ) (A : T.L Unit) : (w529494.shift s A).1 = T.w857491 (-s) A.1 := by
  show (T.shift s Unit A).1 = _
  rw [T.w056433, neg_neg]
theorem w692537 (g : Γ) (s : ℝ) (A : T.L Unit) : a.w694300 g (w529494.shift s A) = w529494.shift s (a.w694300 g A) := by
  apply Subtype.ext
  show a.app g (w529494.shift s A).1 = (w529494.shift s (a.w694300 g A)).1
  rw [w013464, w013464]
  exact a.w857491 g _ _ (T.w455080 _ A.2)
theorem w418826 (g : Γ) : a.w694300 g w529494.base = w529494.base := Subtype.ext (a.o g Unit)
private theorem w351329 (g : Γ) (A B : T.L Unit) : w919496.rel (a.w694300 g A) (a.w694300 g B) = w919496.rel A B := by
  rw [w919496.rel, w919496.rel, ← a.w489403, a.w692111, a.w692111]
theorem w950944 (g : Γ) (n : T.X) (s : ℝ) (hs : 0 ≤ s) :
    a.w694300 g n.pt ≤ w529494.shift s (a.w694300 g n.pt) := by
  rw [← a.w692537]
  exact (a.v171196 g (T.w455080 _ n.pt.2) (T.w455080 _ (w529494.shift s n.pt).2)).2 (n.chain s hs)
theorem w920930 (g : Γ) (n : T.X) : IntegrableOn
    (fun r => w919496.rel (a.w694300 g n.pt) (w529494.shift r w529494.base)) (Set.Ioi 0) := by
  refine n.w342715.congr_fun (fun r _ => ?_) measurableSet_Ioi
  dsimp only
  rw [← a.w351329 g n.pt, a.w692537, a.w418826]
theorem w234837 (g : Γ) (n : T.X) : IntegrableOn
    (fun r => w919496.rel w529494.base (w529494.shift r (a.w694300 g n.pt))) (Set.Ioi 0) := by
  refine n.w217880.congr_fun (fun r _ => ?_) measurableSet_Ioi
  dsimp only
  rw [← a.w351329 g w529494.base, a.w418826, a.w692537]
def w640331 (g : Γ) (n : T.X) : T.X := ⟨a.w694300 g n.pt, a.w950944 g n, a.w920930 g n, a.w234837 g n⟩
theorem w892693 (n : T.X) : a.w640331 1 n = n := v887503.ext (Subtype.ext (a.one _ (T.w455080 _ n.pt.2)))
theorem w726893 (g h : Γ) (n : T.X) : a.w640331 (g * h) n = a.w640331 g (a.w640331 h n) := v887503.ext (Subtype.ext (a.mul g h _ (T.w455080 _ n.pt.2)))
theorem w733720 (g : Γ) : Isometry (a.w640331 g) := Isometry.of_dist_eq fun n n' => by
  simp only [v887503.w299754, v887503.w282760, w640331, ← a.w692537, a.w351329]
theorem w823544 (g : Γ) : a.w640331 g v887503.o = v887503.o := v887503.ext (a.w418826 g)
def v670625 : MulAction Γ T.X where
  smul := a.w640331
  one_smul := a.w892693
  mul_smul := a.w726893
theorem w475469 : ∃ mv : Γ →* (T.X ≃ᵢ T.X), ∀ g n, mv g n = a.w640331 g n :=
  ⟨{ toFun := fun g => ⟨⟨a.w640331 g, a.w640331 g⁻¹, fun n => by rw [← a.w726893, inv_mul_cancel, a.w892693],
       fun n => by rw [← a.w726893, mul_inv_cancel, a.w892693]⟩, a.w733720 g⟩
     map_one' := IsometryEquiv.ext a.w892693
     map_mul' := fun g h => IsometryEquiv.ext (a.w726893 g h) }, fun _ _ => rfl⟩
end w696799

theorem w677320 (T : v556251) {A : Type} (U : A → T.Sub Unit) (gen : T.tow738040.v893965 U)
    {Γ : Type} [Group Γ] (ψ : Γ → A → A) (one : ∀ α, U (ψ 1 α) = U α)
    (mul : ∀ g h α, U (ψ (g * h) α) = U (ψ g (ψ h α)))
    (w907786 : ∀ g {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (α : κ → A), w446596 v →
      T.tow738040.w907786 (v747052.Sub.v814383 v fun i => U (ψ g (α i))) = T.tow738040.w907786 (v747052.Sub.v814383 v fun i => U (α i)))
    (base : ∃ α, U α = T.o ∧ ∀ g, U (ψ g α) = T.o)
    (shift : ∀ t α, ∃ α', U α' = T.w857491 t (U α) ∧ ∀ g, U (ψ g α') = T.w857491 t (U (ψ g α))) :
    ∃ a : T.w696799 Γ, ∀ g α, a.app g (U α) = U (ψ g α) := by
  have c : ∀ g, w774696.v818345 U fun α => U (ψ g α) := fun g =>
    { gen
      mem := fun α => gen.1 _
      isom := fun ι _ e e' => by
        have h := (w801853.w819844 T.tow738040 T.tow738040 U (fun α => U (ψ g α)) gen.1 (fun α => gen.1 _) 1
          (fun v α w573381 => by simpa using w907786 g v α w573381) e e').2
        simpa using h
      base := let ⟨α, h, h'⟩ := base; ⟨α, h, h' g⟩
      shift := fun t α => let ⟨α', h, h'⟩ := shift t α; ⟨α', h, h' g⟩ }
  have c1 : w774696.v818345 U U := by
    have h := c 1
    rwa [show (fun α => U (ψ 1 α)) = U from funext one] at h
  have comp : ∀ g h, ((fun α => U (ψ g α)) ∘ ψ h) = fun α => U (ψ (g * h) α) :=
    fun g h => funext fun α => (mul g h α).symm
  have w069986 : ∀ g {ι : Type} [Fintype ι], ∀ Y ∈ T.C ι, ∃ X, w774696.w003027 U (fun α => U (ψ g α)) X Y := by
    intro g ι _ Y hY
    have h₁ := (c g⁻¹).w076207 hY
    have h₂ := (c g).w076207 h₁.right
    have h₃ := (c g).w028059 (f := ψ g⁻¹) h₁ h₂
    rw [comp, mul_inv_cancel, show (fun α => U (ψ 1 α)) = U from funext one] at h₃
    exact ⟨_, c1.v633342 h₃ (w774696.w003027.v419109 gen hY) ▸ h₂⟩
  refine ⟨{ app := fun g {ι} [Fintype ι] S => (c g).v987712 S
            mem := fun g {ι} [Fintype ι] S hS => ((c g).w076207 hS).right
            one := fun {ι} [Fintype ι] S hS => (c 1).v866769 (by
              rw [show (fun α => U (ψ 1 α)) = U from funext one]; exact w774696.w003027.v419109 gen hS)
            mul := fun g h {ι} [Fintype ι] S hS => (c (g * h)).v866769 (by
              have h' := (c g).w028059 (f := ψ h) ((c h).w076207 hS) ((c g).w076207 ((c h).w076207 hS).right)
              rwa [comp] at h')
            rel := fun g {ι} [Fintype ι] S hS S' hS' => (c g).v557380 ((c g).w076207 hS) ((c g).w076207 hS')
            o := fun g ι [Fintype ι] => (c g).v866769 (c g).w239380
            sup := fun g {ι} [Fintype ι] S hS S' hS' => (c g).v866769 (((c g).w076207 hS).v479243 ((c g).w076207 hS'))
            map := fun g {ι κ} [Fintype ι] [Fintype κ] t S hS => (c g).v866769 ((c g).w994763 t ((c g).w076207 hS))
            w088030 := fun g {ι κ} [Fintype ι] [Fintype κ] t S hS B hB =>
              (c g).v866769 ((c g).w747291 (w069986 g) t ((c g).w076207 hS) ((c g).w076207 hB))
            w530411 := fun g {ι κ} [Fintype ι] [Fintype κ] S hS B hB => (c g).v866769 (((c g).w076207 hS).w530411 ((c g).w076207 hB))
            w857491 := fun g t {ι} [Fintype ι] S hS => (c g).v866769 ((c g).w982153 t ((c g).w076207 hS)) },
    fun g α => (c g).v866769 ((c g).w597345 α)⟩
end v556251

end w357961
