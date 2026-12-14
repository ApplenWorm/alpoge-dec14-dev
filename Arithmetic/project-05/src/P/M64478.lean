module

public import P.M61388
public import P.M64032

@[expose] public section

open Filter Topology
open scoped ENNReal w357961.w286801
noncomputable section
namespace w357961
universe u
open v747052 v747052.Sub

namespace w801853
variable {R : Type} [CommRing R] {A : Type} {M : w961244.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

def v076777 (U V : A → M.tov747052.Sub Unit) (ι : Type) [Fintype ι] : Set (M.tov747052.Sub ι × M.tov747052.Sub ι) :=
  closure (Set.range fun e : w801853 R A ι => (e.eval U, e.eval V))

def v510590 (U : A → M.tov747052.Sub Unit) (ι : Type) [Fintype ι] : Set (M.tov747052.Sub ι) := {S | (S, S) ∈ v076777 U U ι}

def w290682 (U V : A → M.tov747052.Sub Unit) : Prop :=
  ∀ (ι : Type) [Fintype ι] (e e' : w801853 R A ι), M.rel (e.eval V) (e'.eval V) = M.rel (e.eval U) (e'.eval U)

variable {U V : A → M.tov747052.Sub Unit} {S S' T T' : M.tov747052.Sub ι} {B B' : M.tov747052.Sub κ}

theorem w209517 (e : w801853 R A ι) : (e.eval U, e.eval V) ∈ v076777 U V ι := subset_closure ⟨e, rfl⟩

theorem w862505 (a : A) : ((U a).pow ι, (V a).pow ι) ∈ v076777 U V ι := by
  obtain ⟨e, he⟩ := w148252.{u} (R := R) a ι
  simpa only [he] using e.w209517 (U := U) (V := V)

theorem v779880 : (S, S') ∈ v076777 U V ι ↔ ∃ e : ℕ → w801853 R A ι,
    Tendsto (fun n => (e n).eval U) atTop (𝓝 S) ∧ Tendsto (fun n => (e n).eval V) atTop (𝓝 S') := by
  rw [v076777, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨x, hx, h⟩
    choose e he using hx
    obtain rfl : x = fun n => ((e n).eval U, (e n).eval V) := funext fun n => (he n).symm
    exact ⟨e, h.fst_nhds, h.snd_nhds⟩
  · rintro ⟨e, h, h'⟩
    exact ⟨_, fun n => ⟨e n, rfl⟩, h.prodMk_nhds h'⟩

theorem w548698 (h : (S, S') ∈ v076777 U V ι) (h' : (B, B') ∈ v076777 U V κ) :
    (S.w530411 B, S'.w530411 B') ∈ v076777 U V (ι ⊕ κ) := by
  obtain ⟨e, h₁, h₂⟩ := v779880.1 h
  obtain ⟨e', h₁', h₂'⟩ := v779880.1 h'
  exact v779880.2 ⟨fun n => (e n).w530411 (e' n), w286801.w484304 h₁ h₁', w286801.w484304 h₂ h₂'⟩

theorem w070092 {t : Matrix κ ι R} (ht : w446596 t) (h : (S, S') ∈ v076777 U V ι) :
    (S.map t, S'.map t) ∈ v076777 U V κ := by
  obtain ⟨e, h₁, h₂⟩ := v779880.1 h
  exact v779880.2 ⟨fun n => (e n).map t ht, w286801.v118089 t h₁, w286801.v118089 t h₂⟩

theorem w294416 (t : Matrix κ ι R) (h : (S, S') ∈ v076777 U V ι) (h' : (B, B') ∈ v076777 U V κ) :
    (S ⊓ B.v663963 t, S' ⊓ B'.v663963 t) ∈ v076777 U V ι := by
  obtain ⟨e, h₁, h₂⟩ := v779880.1 h
  obtain ⟨e', h₁', h₂'⟩ := v779880.1 h'
  exact v779880.2 ⟨fun n => .w636857 t (e n) (e' n),
    w286801.v691101 h₁ (w286801.v349799 t h₁'), w286801.v691101 h₂ (w286801.v349799 t h₂')⟩

theorem w220944 (t : Matrix κ ι R) (h : (S, S') ∈ v076777 U V ι) (h' : (B, B') ∈ v076777 U V κ) :
    (S.map t ⊔ B, S'.map t ⊔ B') ∈ v076777 U V κ := by
  classical
  simpa only [w182493, Sub.v117787] using w070092 (w611291 t) (w548698 h h')

theorem w757120 [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (w082701 : t * s = 1)
    (h : (S, S') ∈ v076777 U V ι) : (S.v663963 s, S'.v663963 s) ∈ v076777 U V κ := by
  have hle : ∀ X : M.tov747052.Sub ι, X.map t ⊓ X.v663963 s = X.v663963 s := fun X => inf_eq_right.2 <| by
    rw [← Sub.v117787 (X.v663963 s), ← w082701, ← Sub.v708928]
    exact v146988 t (v142627 s X)
  simpa only [hle] using w294416 s (w070092 (w671664.2 ⟨s, w082701⟩) h) h

theorem w696844 (h : (S, S') ∈ v076777 U V ι) (h' : (T, T') ∈ v076777 U V ι) :
    (S ⊔ T, S' ⊔ T') ∈ v076777 U V ι := by
  classical
  simpa only [Sub.v117787] using w220944 1 h h'

theorem w757470 (h : (S, S') ∈ v076777 U V ι) (h' : (T, T') ∈ v076777 U V ι) :
    (S ⊓ T, S' ⊓ T') ∈ v076777 U V ι := by
  classical
  simpa only [Sub.w814341] using w294416 1 h h'

theorem w351542 (hUV : ∀ a, U a ≤ V a) (h : (S, S') ∈ v076777 U V ι) : S ≤ S' :=
  closure_minimal (by rintro _ ⟨e, rfl⟩; exact e.w078826 hUV) w286801.v826455 h

theorem w968363 : S ∈ v510590 U ι ↔ ∃ e : ℕ → w801853 R A ι, Tendsto (fun n => (e n).eval U) atTop (𝓝 S) := by
  simp only [v510590, Set.mem_ofPred_eq, v779880, and_self]

theorem w254934 : IsClosed (v510590 U ι) := isClosed_closure.preimage (continuous_id.prodMk continuous_id)

theorem w557746 {f : A → A} (h : (S, S') ∈ v076777 V (U ∘ f) ι) : S' ∈ v510590 U ι :=
  let ⟨e, _, h₂⟩ := v779880.1 h
  w968363.2 ⟨fun n => (e n).w191653 f, by simpa only [w603351] using h₂⟩

theorem w788106 (h : S ∈ v510590 U ι) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ e : w801853 R A ι, edist S (e.eval U) < ε := by
  obtain ⟨e, he⟩ := w968363.1 h
  obtain ⟨n, hn⟩ := (EMetric.tendsto_nhds.1 he ε hε).exists
  exact ⟨e n, by rwa [edist_comm]⟩

namespace w290682

theorem v557380 (hI : w290682 U V) (h : (S, S') ∈ v076777 U V ι) (h' : (T, T') ∈ v076777 U V ι) :
    M.rel S' T' = M.rel S T := by
  obtain ⟨e, h₁, h₂⟩ := v779880.1 h
  obtain ⟨e', h₁', h₂'⟩ := v779880.1 h'
  exact tendsto_nhds_unique (w286801.w670453 h₂ h₂')
    ((w286801.w670453 h₁ h₁').congr fun n => (hI ι _ _).symm)

theorem v701733 (hI : w290682 U V) (h : (S, S') ∈ v076777 U V ι) (h' : (T, T') ∈ v076777 U V ι) :
    edist S' T' = edist S T := by
  rw [w286801.w162252, w286801.w162252, hI.v557380 h h', hI.v557380 h' h]

theorem v171196 (hI : w290682 U V) (h : (S, S') ∈ v076777 U V ι) (h' : (T, T') ∈ v076777 U V ι) : S' ≤ T' ↔ S ≤ T :=
  ⟨fun hle => M.strict (hI.v557380 h h' ▸ M.w644840 hle), fun hle => M.strict (hI.v557380 h h' ▸ M.w644840 hle)⟩

theorem v633342 (hI : w290682 U V) (h : (S, S') ∈ v076777 U V ι) (h' : (S, T') ∈ v076777 U V ι) : S' = T' :=
  le_antisymm ((hI.v171196 h h').2 le_rfl) ((hI.v171196 h' h).2 le_rfl)

theorem w751790 (hI : w290682 U V) (h : S ∈ v510590 U ι) : ∃ S', (S, S') ∈ v076777 U V ι := by
  obtain ⟨e, he⟩ := w968363.1 h
  have hc : CauchySeq fun n => (e n).eval V := by
    simpa only [EMetric.cauchySeq_iff, hI.v701733 (w209517 _) (w209517 _)] using he.cauchySeq
  obtain ⟨S', hS'⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨S', v779880.2 ⟨e, he, hS'⟩⟩

theorem w167362 (hI : w290682 U V) {f : A → A} {S'' : M.tov747052.Sub ι} (h : (S, S') ∈ v076777 U (U ∘ f) ι)
    (h' : (S', S'') ∈ v076777 U V ι) : (S, S'') ∈ v076777 U (V ∘ f) ι := by
  obtain ⟨e, h₁, h₂⟩ := v779880.1 h
  refine v779880.2 ⟨e, h₁, ?_⟩
  simp only [← w603351] at h₂ ⊢
  simpa only [EMetric.tendsto_nhds, hI.v701733 (w209517 _) h'] using h₂
end w290682
end w801853

end w357961
