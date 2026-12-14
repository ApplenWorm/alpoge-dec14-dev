module
public import P.M91773
public import P.M19577
public import P.M15065

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961
namespace w790957
open v747052 v747052.Sub v556251
variable {T : v556251} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem w440189 (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.w857491 φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨w731342 hS, (w440715 (T.w647272 φ _ w909028)).1 (w366062 φ
    ((w440715 w909028).2 (by rw [T.w616425]; exact ENNReal.zero_ne_top)))⟩) (T.w668624 S (T.o.pow ι) _)

theorem w332222 (hS' : S' ∈ T.C ι) (h : S ≤ S') (φ : ℝ) : T.w282760 S φ ≤ T.w282760 S' φ :=
  ENNReal.toReal_mono (w440189 hS' φ) (T.w473026 h _)

theorem w325898 (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.v857391 S ≤ T.v857391 S' := w332222 hS' h 1

theorem w722763 (hS : T.v229830 S) : T.v609327 S = S := le_antisymm (w309285 hS.1 hS le_rfl) (w253585 hS.1 hS.2.1).2.1

theorem w112036 (t : Matrix κ ι ℤ) (h : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  (v146988 t h).trans (w458927 t _)

theorem w025857 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (φ : ℝ) :
    T.w282760 S φ ≤ (T.rel S (T.w247121 φ S')).toReal + T.w282760 S' φ := by
  have h₁ : T.rel S (T.w247121 φ S') ≠ ∞ :=
    ne_top_of_le_ne_top (w440189 hS φ) (T.w895721 S le_sup_right)
  unfold v556251.w282760
  rw [← ENNReal.toReal_add h₁ (w440189 hS' φ)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h₁, w440189 hS' φ⟩) ?_
  exact (T.w668624 _ (T.w247121 φ S') _).trans_eq (by rw [v556251.w247121, T.w899563])

theorem w128185 {α : Type} {l : Filter α} [l.NeBot] {A : α → T.Sub ι} (hA : ∀ x, T.v229830 (A x))
    (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (h : ∀ φ, Tendsto (fun x => T.w282760 (A x) φ) l (𝓝 (T.w282760 S φ))) :
    T.v229830 S ∧ Tendsto (fun x => T.v857391 (A x)) l (𝓝 (T.v857391 S)) := by
  have hr : Tendsto (fun x => T.v857391 (A x)) l (𝓝 (T.v857391 S)) := h 1
  refine ⟨(w482162 hS ho).2 fun φ hφ => tendsto_nhds_unique (h φ) ?_, hr⟩
  have e : ∀ x, T.w282760 (A x) φ = φ * T.v857391 (A x) := fun x => (w482162 (hA x).1 (hA x).2.1).1 (hA x) φ hφ
  simpa only [e] using hr.const_mul φ

theorem w531474 {A : ℕ → T.Sub ι} (hA : ∀ n, T.v229830 (A n)) (mono : Monotone A) :
    ∃ S, T.v229830 S ∧ (∀ n, A n ≤ S) ∧ Tendsto (fun n => T.v857391 (A n)) atTop (𝓝 (T.v857391 S)) := by
  obtain ⟨⟨hS, up, least⟩, lim⟩ := w999017 (A := fun t : ℝ≥0 => A ⌊t⌋₊) (fun t => (hA _).1)
    (mono.comp Nat.floor_mono) w909028 fun t => (hA _).2.1
  set S := T.v164534 (Set.range fun t : ℝ≥0 => A ⌊t⌋₊)
  have hA' : ∀ n, A n ≤ S := fun n => by simpa using up _ ⟨(n : ℝ≥0), rfl⟩
  have ho : S ≤ T.o.pow ι := least _ w909028 (by rintro _ ⟨t, rfl⟩; exact (hA _).2.1)
  refine (fun h => ⟨S, h.1, hA', h.2⟩) (w128185 hA hS ho fun φ => ?_)
  have r : Tendsto (fun n : ℕ => (T.rel S (T.w247121 φ (A n))).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((lim φ).comp (tendsto_natCast_atTop_atTop (R := ℝ≥0)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [sub_zero] using tendsto_const_nhds.sub r)
    tendsto_const_nhds (fun n => by linarith [w025857 hS (hA n).1 φ]) (fun n => w332222 hS (hA' n) φ)

theorem w586225 {A : ℕ → T.Sub ι} (hA : ∀ n, T.v229830 (A n)) (anti : Antitone A) :
    ∃ S, T.v229830 S ∧ (∀ n, S ≤ A n) ∧ Tendsto (fun n => T.v857391 (A n)) atTop (𝓝 (T.v857391 S)) := by
  obtain ⟨⟨hS, low, -⟩, lim⟩ := w281191 (A := fun t : ℝ => A ⌊t⌋₊) (fun t => (hA _).1)
    (anti.comp_monotone Nat.floor_mono)
  set S := T.w891779 (Set.range fun t : ℝ => A ⌊t⌋₊)
  have hA' : ∀ n, S ≤ A n := fun n => by simpa using low _ ⟨(n : ℝ), rfl⟩
  have ho : S ≤ T.o.pow ι := (hA' 0).trans (hA 0).2.1
  refine (fun h => ⟨S, h.1, hA', h.2⟩) (w128185 hA hS ho fun φ => ?_)
  have r : Tendsto (fun n : ℕ => (T.rel (A n) (T.w247121 φ S)).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((lim φ).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using r.add (tendsto_const_nhds (x := T.w282760 S φ)))
    (fun n => w332222 (hA n).1 (hA' n) φ)
    (fun n => w025857 (hA n).1 hS φ)

variable (T ι) in
def w459909 : Type := {S : T.Sub ι // T.v229830 S}

def w511837 (S : T.Sub ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : w459909 T ι := ⟨T.v609327 S, (w253585 hS ho).1⟩

instance : SemilatticeInf (w459909 T ι) := Subtype.semilatticeInf fun _ _ => v229830.v467638

theorem w217889 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : S ≤ (w511837 S hS ho).1 := (w253585 hS ho).2.1

instance : Lattice (w459909 T ι) where
  sup X Y := w511837 (X.1 ⊔ Y.1) ((T.C ι).sup_mem X.2.1 Y.2.1) (sup_le X.2.2.1 Y.2.2.1)
  le_sup_left _ _ := le_sup_left.trans (w217889 _ _)
  le_sup_right _ _ := le_sup_right.trans (w217889 _ _)
  sup_le X Y Z h h' := w309285 ((T.C ι).sup_mem X.2.1 Y.2.1) Z.2 (sup_le h h')
  __ := (inferInstance : SemilatticeInf (w459909 T ι))

theorem w898197 (X Y : w459909 T ι) : T.v857391 (X ⊔ Y).1 + T.v857391 (X ⊓ Y).1 = T.v857391 X.1 + T.v857391 Y.1 := by
  have := w679105 X.2.1 X.2.2.1 Y.2.1 Y.2.2.1
  rwa [w722763 X.2, w722763 Y.2, w722763 (X.2.v467638 Y.2)] at this

theorem w107475 : StrictMono fun X : w459909 T ι => T.v857391 X.1 := fun X Y h =>
  (w325898 Y.2.1 h.le).lt_of_ne fun e => h.ne (Subtype.ext (X.2.v561332 Y.2 h.le e.ge))

instance : w919496 (w459909 T ι) where
  val X := T.v857391 X.1
  w391512 := w898197
  strict := w107475
  up A h _ := (w531474 (fun n => (A n).2) h).elim fun S hS => ⟨⟨S, hS.1⟩, hS.2⟩
  down A h _ := (w586225 (fun n => (A n).2) h).elim fun S hS => ⟨⟨S, hS.1⟩, hS.2⟩

def w536733 (t : Matrix κ ι ℤ) (X : w459909 T ι) : w459909 T κ :=
  w511837 (X.1.map t) (T.w944867 t _ X.2.1) (w112036 t X.2.2.1)

theorem w642127 (t : Matrix κ ι ℤ) : Monotone (w536733 (T := T) t) := fun X Y h =>
  w309285 (T.w944867 t _ X.2.1) (w536733 t Y).2 ((v146988 t h).trans (w217889 _ _))

theorem w789067 (hS : T.v229830 S) (t : Matrix κ ι ℤ) :
    T.v857391 S = T.v857391 (T.v609327 (S.map t)) + T.v857391 (S ⊓ v663963 t ⊥) := by
  have := w539922 t hS.1 hS.2.1
  rwa [w722763 hS, w722763 (hS.w088030 t w762388.1)] at this

theorem w891981 (t : Matrix κ ι ℤ) (X Y : w459909 T ι) : w919496.v560712 (w536733 t X) (w536733 t Y) ≤ w919496.v560712 X Y := by
  refine w919496.w773081 (w642127 t) (fun a b h => ?_) X Y
  have hk : T.v857391 (b.1 ⊓ v663963 t ⊥) ≤ T.v857391 (a.1 ⊓ v663963 t ⊥) :=
    w325898 (a.2.w088030 t w762388.1).1 (inf_le_inf_right _ h)
  show T.v857391 (T.v609327 _) - T.v857391 (T.v609327 _) ≤ T.v857391 a.1 - T.v857391 b.1
  linarith [w789067 a.2 t, w789067 b.2 t]

end w790957
end w357961
