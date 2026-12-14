module
public import P.M66984
public import P.M70407

@[expose] public section

noncomputable section
namespace w357961.w080701
open v747052 w904492
variable {K : Type} [Field K] {M : w322504.{0} K} (O : M.Sub Unit)

def v500975 : M.W →ₗ[K] (w904492.v728589 ⊤ O le_top).W where
  toFun w := Submodule.Quotient.mk ⟨fun _ => w, trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem w576980 : Function.Surjective (v500975 O) := fun q => by
  obtain ⟨⟨v, -⟩, rfl⟩ := Submodule.Quotient.mk_surjective
    (O.1.comap (⊤ : M.Sub Unit).1.subtype) (q : (⊤ : M.Sub Unit).1 ⧸ O.1.comap (⊤ : M.Sub Unit).1.subtype)
  exact ⟨v (), rfl⟩

variable {O}

theorem w683991 {w : M.W} : v500975 O w = 0 ↔ (fun _ => w) ∈ O.1 := Submodule.Quotient.mk_eq_zero _

theorem w302327 {f : M.tov747052.w775052} (hf : Stab f O) {w : M.W} (hw : v500975 O w = 0) : v500975 O (f.1 w) = 0 :=
  w683991.2 (v747052.Sub.v186788.1 hf (v747052.Sub.w046610.2 ⟨_, w683991.1 hw, rfl⟩))

theorem w243347 {ι : Type} [Fintype ι] {S : M.Sub ι} {y} :
    y ∈ (v163401 ⊤ O le_top ι S).1 ↔ ∃ x ∈ S.1, (fun i => v500975 O (x i)) = y := by
  have spec := (w242266 ⊤ O le_top).choose_spec ι S
  simp only [w800802, inf_top_eq] at spec
  constructor
  · intro hy
    choose x hx using fun i => w576980 O (y i)
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 ((spec fun p => x p.1).1
      ⟨fun _ => trivial, show (fun i => v500975 O (x i)) ∈ _ from funext hx ▸ hy⟩)
    refine ⟨a, ha, funext fun i => ?_⟩
    rw [← hx i, show x i = a i + b i from (congrFun e i).symm, map_add,
      w683991.2 ((w380618 _ b).1 hb i), add_zero]
  · rintro ⟨x, hx, rfl⟩
    exact ((spec fun p => x p.1).2 (Submodule.mem_sup_left hx)).2

theorem w746122 : v163401 ⊤ O le_top Unit ⊤ = ⊤ := by
  obtain ⟨S, hS⟩ := w318696 ⊤ O le_top Unit ⊤
  exact top_unique (hS.symm.le.trans ((v163401 ⊤ O le_top Unit).monotone le_top))

theorem w448424 {S T : M.Sub Unit} : v163401 ⊤ O le_top Unit S ≤ v163401 ⊤ O le_top Unit T ↔ S ≤ T ⊔ O := by
  refine ⟨fun h => v747052.Sub.v186788.2 fun x hx => ?_, fun h => v747052.Sub.v186788.2 fun y hy => ?_⟩
  · obtain ⟨t, ht, e⟩ := w243347.1 (v747052.Sub.v186788.1 h (w243347.2 ⟨x, hx, rfl⟩))
    have hxt : v500975 O (x () - t ()) = 0 := by rw [map_sub, ← congrFun e (), sub_self]
    exact Submodule.mem_sup.2 ⟨t, ht, x - t, w683991.1 hxt, add_sub_cancel t x⟩
  · obtain ⟨x, hx, rfl⟩ := w243347.1 hy
    obtain ⟨t, ht, o, ho, rfl⟩ := Submodule.mem_sup.1 (v747052.Sub.v186788.1 h hx)
    refine w243347.2 ⟨t, ht, funext fun i => ?_⟩
    rw [Pi.add_apply, map_add, (w683991 (w := o i)).2 ho, add_zero]

theorem w146296 {J : Sort*} (A : J → M.Sub Unit) :
    v163401 ⊤ O le_top Unit (⨆ j, A j) = ⨆ j, v163401 ⊤ O le_top Unit (A j) := by
  have gc : GaloisConnection (v163401 ⊤ O le_top Unit)
      (fun X => (w318696 ⊤ O le_top Unit X).choose ⊔ O) := fun S X => by
    have h := w448424 (O := O) (S := S) (T := (w318696 ⊤ O le_top Unit X).choose)
    rwa [(w318696 ⊤ O le_top Unit X).choose_spec] at h
  exact gc.l_iSup

theorem w209937 (S : M.Sub Unit) : w322504.w553964 (v163401 ⊤ O le_top Unit S) ≤ w322504.w553964 S := by
  have h₁ := w322504.w847496 (S ⊓ w264436 fun _ : Unit => O)
  have h₂ := w322504.w367611.monotone (inf_le_left : (S ⊓ w264436 fun _ : Unit => (⊤ : M.Sub Unit)) ≤ S)
  rw [w785871]
  linarith

theorem w608276 {f : M.tov747052.w775052} (hf : Stab f O) :
    ∃ g : (w904492.v728589 ⊤ O le_top).tov747052.w775052, ∀ w, g.1 (v500975 O w) = v500975 O (f.1 w) := by
  let ψ := (LinearMap.compLeft f.1 Unit).restrict (p := (⊤ : M.Sub Unit).1) (q := (⊤ : M.Sub Unit).1)
    fun _ _ => trivial
  let φ : Module.End K (w904492.v728589 ⊤ O le_top).W := Submodule.mapQ _ _ ψ
    fun x hx => v747052.Sub.v186788.1 hf (v747052.Sub.w046610.2 ⟨x.1, hx, rfl⟩)
  have hφ : ∀ w, φ (v500975 O w) = v500975 O (f.1 w) := fun _ => rfl
  refine ⟨⟨φ, (v163401 ⊤ O le_top (Unit ⊕ Unit) (v747052.v076777 f)).1, (v163401 ⊤ O le_top (Unit ⊕ Unit) (v747052.v076777 f)).2,
    fun y => w243347.trans ⟨?_, fun hy => ?_⟩⟩, hφ⟩
  · rintro ⟨x, hx, rfl⟩
    show v500975 O (x (.inr ())) = φ (v500975 O (x (.inl ())))
    rw [hφ, v747052.v714250.1 hx]
  · obtain ⟨a, ha⟩ := w576980 O (y (.inl ()))
    refine ⟨Sum.elim (fun _ => a) (fun _ => f.1 a), v747052.v714250.2 rfl, funext ?_⟩
    rintro (⟨⟩ | ⟨⟩)
    · exact ha
    · exact (hφ a).symm.trans (ha ▸ hy).symm

private theorem w374412 {g g' : (w904492.v728589 ⊤ O le_top).tov747052.w775052} (h : ∀ w, g.1 (v500975 O w) = g'.1 (v500975 O w)) :
    g = g' := Subtype.ext (LinearMap.ext fun q => by obtain ⟨w, rfl⟩ := w576980 O q; exact h w)

variable (O) in
theorem w374874 : ∃ Φ : w852413 O →ₐ[K] (w904492.v728589 ⊤ O le_top).tov747052.w775052,
    ∀ f w, (Φ f).1 (v500975 O w) = v500975 O (f.1.1 w) := by
  choose g hg using fun f : w852413 O => w608276 (O := O) f.2
  refine ⟨{ toFun := g
            map_one' := w374412 fun w => by rw [hg]; rfl
            map_mul' := fun a b => w374412 fun w => by
              rw [hg]
              show _ = (g a).1 ((g b).1 (v500975 O w))
              rw [hg, hg]
              rfl
            map_zero' := w374412 fun w => by rw [hg]; exact map_zero (v500975 O)
            map_add' := fun a b => w374412 fun w => by
              rw [hg]
              show v500975 O (a.1.1 w + b.1.1 w) = (g a).1 (v500975 O w) + (g b).1 (v500975 O w)
              rw [map_add, hg, hg]
            commutes' := fun c => w374412 fun w => by
              rw [hg]; exact map_smul (v500975 O) c w }, hg⟩

variable (O) in
def w627422 : w852413 O →ₐ[K] (w904492.v728589 ⊤ O le_top).tov747052.w775052 := (w374874 O).choose

theorem w900250 (f : w852413 O) (w : M.W) : (w627422 O f).1 (v500975 O w) = v500975 O (f.1.1 w) :=
  (w374874 O).choose_spec f w

theorem w579259 (f : w852413 O) (S : M.Sub Unit) :
    (v163401 ⊤ O le_top Unit S).v945542 (w627422 O f) = v163401 ⊤ O le_top Unit (S.v945542 f.1) := by
  refine v747052.Sub.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := v747052.Sub.w046610.1 hy
    obtain ⟨x, hx, rfl⟩ := w243347.1 hz
    exact w243347.2 ⟨_, v747052.Sub.w046610.2 ⟨x, hx, rfl⟩, funext fun i => (w900250 f (x i)).symm⟩
  · obtain ⟨x', hx', rfl⟩ := w243347.1 hy
    obtain ⟨x, hx, rfl⟩ := v747052.Sub.w046610.1 hx'
    exact v747052.Sub.w046610.2 ⟨_, w243347.2 ⟨x, hx, rfl⟩, funext fun i => w900250 f (x i)⟩

theorem w207598 (f : w852413 O) : v825352 (w627422 O f) = v163401 ⊤ O le_top Unit (v825352 f.1) := by
  unfold v825352
  rw [← w579259, w746122]

theorem w422001 {f : w852413 O} (h : v825352 f.1 ≤ O) : w627422 O f = 0 := w374412 fun w => by
  rw [w900250]
  exact w683991.2 (v747052.Sub.v186788.1 h (v747052.Sub.w046610.2 ⟨fun _ => w, trivial, rfl⟩))

theorem Stab.w199037 {f : w852413 O} {T : M.Sub Unit} (h : Stab f.1 T) : Stab (w627422 O f) (v163401 ⊤ O le_top Unit T) := by
  show (v163401 ⊤ O le_top Unit T).v945542 (w627422 O f) ≤ _
  rw [w579259]
  exact (v163401 ⊤ O le_top Unit).monotone h
end w357961.w080701
