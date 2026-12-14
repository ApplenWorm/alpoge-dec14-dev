module

public import P.M64478
public import P.M25422

@[expose] public section

open Filter Topology
open scoped ENNReal w357961.w286801
noncomputable section
namespace w357961
universe u
open v747052 v747052.Sub w801853

structure v000409 {R : Type} [CommRing R] (M : w961244.{u} R) (A : Type) where
  U : A → M.tov747052.Sub Unit
  o : A
  σ : ℝ → A → A
  isom : ∀ s, w290682 U (U ∘ σ s)
  w005072 : ∀ s t a, U (σ (s + t) a) = U (σ s (σ t a))
  w871329 : ∀ a, U (σ 0 a) = U a
  fin : ∀ a, M.rel (U a) (U o) ≠ ∞ ∧ M.rel (U o) (U a) ≠ ∞
  chain : ∀ s, 0 ≤ s → ∀ a, U a ≤ U (σ s a)
  w682768 : ∀ s, 0 ≤ s → M.rel (U (σ s o)) (U o) = ENNReal.ofReal s

namespace v000409
variable {R : Type} [CommRing R] {M : w961244.{u} R} {A : Type} (X : v000409 M A) {ι κ : Type} [Fintype ι]
  [Fintype κ]

def L (ι : Type) [Fintype ι] : Sublattice (M.tov747052.Sub ι) where
  carrier := v510590 X.U ι
  supClosed' _ h _ h' := w696844 h h'
  infClosed' _ h _ h' := w757470 h h'

def v266053 (s : ℝ) (S : X.L ι) : X.L ι :=
  ⟨((X.isom s).w751790 S.2).choose,
    w557746 ((X.isom s).w751790 S.2).choose_spec⟩

theorem w873189 (s : ℝ) (S : X.L ι) :
    (S.1, (X.v266053 s S).1) ∈ v076777 X.U (X.U ∘ X.σ s) ι := by
  exact ((X.isom s).w751790 S.2).choose_spec
theorem w624513 {s : ℝ} {S : X.L ι} {S' : M.tov747052.Sub ι}
    (h : (S.1, S') ∈ v076777 X.U (X.U ∘ X.σ s) ι) :
    (X.v266053 s S).1 = S' := by
  exact (X.isom s).v633342 (X.w873189 s S) h
theorem w440646 (s t : ℝ) (S : X.L ι) :
    X.v266053 (s + t) S = X.v266053 s (X.v266053 t S) := by
  have h := (X.isom s).w167362 (X.w873189 t S) (X.w873189 s _)
  exact Subtype.ext (X.w624513 (by simpa only [Function.comp_def, X.w005072] using h))
theorem w689665 (S : X.L ι) : X.v266053 0 S = S := by
  exact Subtype.ext (X.w624513 (by simp only [Function.comp_def, X.w871329]; exact S.2))
def shift (s : ℝ) (ι : Type) [Fintype ι] : X.L ι ≃o X.L ι where
  toFun := X.v266053 s
  invFun := X.v266053 (-s)
  left_inv S := by rw [← w440646, neg_add_cancel, w689665]
  right_inv S := by rw [← w440646, add_neg_cancel, w689665]
  map_rel_iff' := (X.isom s).v171196 (X.w873189 s _) (X.w873189 s _)

theorem w874982 (s : ℝ) (a : A) :
    (X.v266053 s ⟨(X.U a).pow ι, w862505 a⟩).1 = (X.U (X.σ s a)).pow ι := by
  exact X.w624513 (w862505 a)
theorem w036441 {S : M.tov747052.Sub ι} (hS : S ∈ X.L ι) :
    M.rel S ((X.U X.o).pow ι) ≠ ∞ ∧ M.rel ((X.U X.o).pow ι) S ≠ ∞ := by
  obtain ⟨e, he⟩ := w788106 hS one_pos
  have h₁ := w231009 (V := fun _ => X.U X.o) (fun a => (X.fin a).1) e
  have h₂ := w231009 (U := fun _ => X.U X.o) (fun a => (X.fin a).2) e
  rw [v499263] at h₁ h₂
  exact ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(le_self_add.trans_lt he).ne_top, h₁⟩)
      (M.w668624 _ _ _),
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h₂, (le_add_self.trans_lt he).ne_top⟩)
      (M.w668624 _ _ _)⟩
theorem w912137 {s : ℝ} (hs : 0 ≤ s) :
    M.rel ((X.U (X.σ s X.o)).pow ι) ((X.U X.o).pow ι) = ENNReal.ofReal (s * Fintype.card ι) := by
  rw [M.w961527, X.w682768 s hs, ENNReal.ofReal_mul hs, ENNReal.ofReal_natCast, mul_comm]
def w333826 : w738040.{u} R where
  tow961244 := M
  o := X.U X.o
  L := X.L
  w217317 _ _ := w862505 X.o
  fin _ h := X.w036441 h
  w911396 t _ h _ h' := w294416 t h h'
  w429455 t _ h _ h' := w220944 t h h'
  map_mem' _ s w082701 :=
    ⟨fun _ h => w070092 (w671664.2 ⟨s, w082701⟩) h, fun _ h => w757120 w082701 h⟩
  w529293 _ h _ h' := w548698 h h'
  closed _ _ h hlim := w254934.mem_of_tendsto (w286801.w373976.2 hlim) (.of_forall h)
  shift := X.shift
  shift_add s t _ _ := X.w440646 s t
  w067730 s _ _ S T := (X.isom s).v557380 (X.w873189 s S) (X.w873189 s T)
  w415033 s _ _ hs :=
    ⟨w351542 (X.chain s hs) (X.w873189 s ⟨_, w862505 X.o⟩),
      (congrArg (M.rel · _) (X.w874982 s X.o)).trans (X.w912137 hs)⟩
  w939556 s _ _ _ _ t S B :=
    X.w624513 (w220944 t (X.w873189 s S) (X.w873189 s B))
  w050510 s _ _ _ _ t S B :=
    X.w624513 (w294416 t (X.w873189 s S) (X.w873189 s B))
  w000929 r _ _ _ _ _ _ s w082701 S :=
    ⟨X.w624513 (w070092 (w671664.2 ⟨s, w082701⟩) (X.w873189 r S)),
      X.w624513 (w757120 w082701 (X.w873189 r S))⟩
  w131193 r _ _ _ _ S B :=
    X.w624513 (w548698 (X.w873189 r S) (X.w873189 r B))

theorem w543586 (φ : ℝ) (ι : Type) [Fintype ι] : X.w333826.w206993 φ ι = (X.U (X.σ (-φ) X.o)).pow ι := by
  exact X.w874982 (-φ) X.o
theorem gen : X.w333826.v893965 X.U := by
  exact ⟨fun a => w209517 (w801853.gen a), fun _ _ _ hS _ hε => w788106 hS hε⟩
theorem w604986 (s : ℝ) (a : A) (h : X.U a ∈ X.w333826.L Unit) :
    (X.w333826.shift s Unit ⟨_, h⟩).1 = X.U (X.σ s a) := by
  exact X.w624513 (S := ⟨_, h⟩) (w209517 (w801853.gen a))
theorem w342977 {α : Type} {l : Filter α} {V V' : α → M.tov747052.Sub Unit}
    (h : ∀ a, M.w623087 l (fun _ => X.U a) V) (h' : ∀ a, M.w623087 l V' fun _ => X.U a) {S : M.tov747052.Sub ι}
    (hS : S ∈ X.L ι) :
    Tendsto (fun x => M.rel S ((V x).pow ι) + M.rel ((V' x).pow ι) S) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨e, he⟩ := w788106 hS (ENNReal.half_pos hε.ne')
  have h₁ := w880708 (U := fun _ => X.U) (V := fun x _ => V x) h e
  have h₂ := w880708 (U := fun x _ => V' x) (V := fun _ => X.U) h' e
  simp only [v499263] at h₁ h₂
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (by simpa using h₁.add h₂) _
    (ENNReal.half_pos hε.ne')] with x hx
  refine le_trans ?_ ((add_le_add he.le hx).trans_eq (ENNReal.add_halves ε))
  exact (add_le_add (M.w668624 _ (e.eval X.U) _)
    (M.w668624 _ (e.eval X.U) _)).trans_eq (by rw [w286801.w162252]; ring)
theorem w050328 (h : ∀ a, M.w623087 atTop (fun _ => X.U a) fun φ : ℝ => X.U (X.σ φ X.o))
    (h' : ∀ a, M.w623087 atTop (fun φ : ℝ => X.U (X.σ (-φ) X.o)) fun _ => X.U a) : X.w333826.w733139 := by
  exact ⟨fun s hs ι _ A => w351542 (X.chain s hs) (X.w873189 s A),
    fun A hA => by simp only [X.w543586, neg_neg]; exact X.w342977 h h' hA⟩
end v000409

end w357961
