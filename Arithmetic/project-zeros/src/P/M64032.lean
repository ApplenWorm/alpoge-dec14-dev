module

public import P.M24769

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace w357961
universe u

namespace w286801
variable {R : Type} [CommRing R] {M : w961244.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w654087 (A B C : M.tov747052.Sub ι) :
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by
  calc M.rel A C + M.rel C A ≤ (M.rel A B + M.rel B C) + (M.rel C B + M.rel B A) :=
        add_le_add (M.w668624 _ _ _) (M.w668624 _ _ _)
    _ = M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by ring

theorem w015167 {A B : M.tov747052.Sub ι} (h : M.rel A B + M.rel B A = 0) : A = B := by
  obtain ⟨h1, h2⟩ := add_eq_zero.1 h
  exact le_antisymm (M.strict h1) (M.strict h2)

scoped instance w215031 : EMetricSpace (M.tov747052.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by simp [M.w644840 le_rfl]
  edist_comm A B := add_comm _ _
  edist_triangle := w654087
  eq_of_edist_eq_zero := w015167

theorem w162252 (A B : M.tov747052.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl

theorem w276056 (A B : M.tov747052.Sub ι) : M.rel A B ≤ edist A B := le_self_add

theorem w678869 (A B : M.tov747052.Sub ι) : M.rel A B ≤ edist B A := le_add_self

theorem w373976 {α : Type*} {l : Filter α} {A : α → M.tov747052.Sub ι} {B : M.tov747052.Sub ι} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x => M.rel (A x) B + M.rel B (A x)) l (𝓝 0) :=
  _root_.tendsto_iff_edist_tendsto_0

theorem w505688 : Continuous fun p : M.tov747052.Sub ι × M.tov747052.Sub ι => M.rel p.1 p.2 := by
  refine _root_.continuous_of_le_add_edist 2 (by norm_num) fun p q => ?_
  have h1 : edist p.1 q.1 ≤ edist p q := Prod.edist_eq p q ▸ le_max_left _ _
  have h2 : edist p.2 q.2 ≤ edist p q := Prod.edist_eq p q ▸ le_max_right _ _
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1 + (M.rel q.1 q.2 + M.rel q.2 p.2) :=
        (M.w668624 _ q.1 _).trans (by gcongr; exact M.w668624 _ _ _)
    _ ≤ edist p q + (M.rel q.1 q.2 + edist p q) := by
        gcongr
        exacts [(w276056 _ _).trans h1, (w678869 _ _).trans h2]
    _ = M.rel q.1 q.2 + 2 * edist p q := by ring

theorem w762143 {f : M.tov747052.Sub ι → M.tov747052.Sub κ}
    (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) : Continuous f :=
  (LipschitzWith.of_edist_le fun A B => add_le_add (h A B) (h B A)).continuous

theorem w579395 {μ : Type} [Fintype μ]
    {f : M.tov747052.Sub ι → M.tov747052.Sub κ → M.tov747052.Sub μ}
    (h : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') :
    Continuous fun p : M.tov747052.Sub ι × M.tov747052.Sub κ => f p.1 p.2 := by
  refine (show LipschitzWith 2 _ from fun p q => ?_).continuous
  have h1 : edist p.1 q.1 ≤ edist p q := Prod.edist_eq p q ▸ le_max_left _ _
  have h2 : edist p.2 q.2 ≤ edist p q := Prod.edist_eq p q ▸ le_max_right _ _
  calc edist (f p.1 p.2) (f q.1 q.2) ≤ edist p.1 q.1 + edist p.2 q.2 := by
        rw [w162252, w162252, w162252]
        calc _ ≤ M.rel p.1 q.1 + M.rel p.2 q.2 + (M.rel q.1 p.1 + M.rel q.2 p.2) :=
              add_le_add (h _ _ _ _) (h _ _ _ _)
          _ = _ := by ring
    _ ≤ edist p q + edist p q := add_le_add h1 h2
    _ = (2 : NNReal) * edist p q := by rw [ENNReal.coe_ofNat, two_mul]

theorem v580623 (t : Matrix κ ι R) : Continuous (v747052.Sub.map (M := M.tov747052) t) :=
  w762143 fun A B => M.w112482 t A B

theorem w089563 (t : Matrix κ ι R) : Continuous (v747052.Sub.v663963 (M := M.tov747052) t) :=
  w762143 fun A B => M.w623030 t A B

theorem v590385 : Continuous fun p : M.tov747052.Sub ι × M.tov747052.Sub ι => p.1 ⊓ p.2 :=
  w579395 (f := fun A B => A ⊓ B) fun _ _ _ _ => M.w989939 _ _ _ _

theorem v088655 : Continuous fun p : M.tov747052.Sub ι × M.tov747052.Sub ι => p.1 ⊔ p.2 :=
  w579395 (f := fun A B => A ⊔ B) fun _ _ _ _ => M.w168318 _ _ _ _

theorem w629778 : Continuous fun p : M.tov747052.Sub ι × M.tov747052.Sub κ => p.1.w530411 p.2 :=
  w579395 (f := fun A B => A.w530411 B) fun _ _ _ _ => (M.w004905 _ _ _ _).le

section Tendsto
variable {α : Type*} {l : Filter α} {A A' : α → M.tov747052.Sub ι} {S S' : M.tov747052.Sub ι}
  {B : α → M.tov747052.Sub κ} {T : M.tov747052.Sub κ}

theorem w670453 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (w505688.tendsto (S, S')).comp (h.prodMk_nhds h')

theorem v118089 (t : Matrix κ ι R) (h : Tendsto A l (𝓝 S)) :
    Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((v580623 t).tendsto S).comp h

theorem v349799 (t : Matrix κ ι R) (h : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).v663963 t) l (𝓝 (T.v663963 t)) :=
  ((w089563 t).tendsto T).comp h

theorem v691101 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) :=
  (v590385.tendsto (S, S')).comp (h.prodMk_nhds h')

theorem w484304 (h : Tendsto A l (𝓝 S)) (h' : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (A x).w530411 (B x)) l (𝓝 (S.w530411 T)) :=
  by
    have hc := ((w629778 (M := M) (ι := ι) (κ := κ)).tendsto (S, T)).comp
      (h.prodMk_nhds h')
    simp only [Function.comp_def] at hc
    exact hc
end Tendsto

theorem v826455 : IsClosed {p : M.tov747052.Sub ι × M.tov747052.Sub ι | p.1 ≤ p.2} := by
  have h : ∀ p : M.tov747052.Sub ι × M.tov747052.Sub ι, p.1 ≤ p.2 ↔ M.rel p.1 p.2 = 0 :=
    fun p => ⟨M.w644840, M.strict⟩
  simp_rw [h]
  exact isClosed_eq w505688 continuous_const

private theorem w337911 {u : ℕ → M.tov747052.Sub ι} (hu : CauchySeq u) :
    ∃ E, Tendsto u atTop (𝓝 E) := by
  obtain ⟨E, hE⟩ := M.complete.w645728 u fun ε hε => by
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hu ε hε
    exact ⟨N, fun m hm n hn => (w276056 _ _).trans (hN m hm n hn).le⟩
  exact ⟨E, w373976.2 hE⟩

theorem w717399 (u : ℕ → M.tov747052.Sub ι) (h : ∑' j, edist (u j) (u (j + 1)) ≠ ∞) :
    ∃ E, Tendsto u atTop (𝓝 E) :=
  w337911 (cauchySeq_of_edist_le_of_tsum_ne_top _ (fun _ => le_rfl) h)

scoped instance w748750 : CompleteSpace (M.tov747052.Sub ι) :=
  EMetric.complete_of_cauchySeq_tendsto fun _ hu => w337911 hu
end w286801

end w357961
