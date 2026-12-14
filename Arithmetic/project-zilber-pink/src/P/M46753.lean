module

public import P.M57263
public import P.M09775
import P.M56375
import P.M50951
import P.M18360
import P.M33384
import P.M83562

@[expose] public section

open Filter Topology

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w080701.w839857

open w903466 w322504 v747052 v747052.Sub

variable {K : Type} [Field K] {M N : w322504.{0} K} {ι : Type} [Fintype ι] {a b : M.F}

def w560901 (a b : M.F) (e : M.tov747052.w775052) : Prop :=
  e * e = e ∧ ∀ U, w560912.w911999 a b U → U.v945542 e ≤ U

def v916798 (a b : M.F) (S : M.Sub ι) : Prop := ∀ e, w560901 a b e → S.v945542 e ≤ S

theorem w270464 : v916798 a b (⊥ : M.Sub ι) := fun e _ => by rw [w257148]

theorem v916798.v479243 {S T : M.Sub ι} (hS : v916798 a b S) (hT : v916798 a b T) : v916798 a b (S ⊔ T) :=
  fun e he => by rw [w772535]; exact sup_le_sup (hS e he) (hT e he)

theorem w897183 (v : ι → K) {U : M.Sub Unit} (hU : w560912.w911999 a b U) : v916798 a b (U.v345744 v) :=
  fun e he => by rw [v747052.Sub.v345744, Sub.w312588]; exact v146988 _ (he.2 U hU)

theorem w621171 (h : w560912.w880964 a b) (t : ℝ) :
    ∃ e, w560901 a b e ∧ v945542 e ⊤ = a.step t := by
  obtain ⟨e, he, hA, hB⟩ := w009068 (h.w497637 t)
  refine ⟨e, ⟨he, fun U hU => ?_⟩, hA⟩
  set B' := ⨆ s ∈ Set.Ioi (-t), b.step s
  have w105405 : ∀ w : Unit → M.W, (fun i => e.1 (w i)) ∈ (a.step t).1 :=
    fun w => hA ▸ ⟨w, trivial, rfl⟩
  have w163393 : ∀ w : Unit → M.W, (fun i => (1 - e).1 (w i)) ∈ B'.1 := fun w => hB ▸ ⟨w, trivial, rfl⟩
  have kill : ∀ w : Unit → M.W, w ∈ B'.1 → (fun i => e.1 (w i)) = 0 := fun w hw =>
      funext fun i => by
    simpa [show (1 - e).1 = 1 - e.1 from rfl] using (w275936
      (IsIdempotentElem.one_sub (show IsIdempotentElem e from he))).1 (hB ▸ hw) i
  have bound : ∀ r < t, a.v008408 {r} = 0 → w553964 (U ⊔ U.v945542 e) ≤ w553964 U +
      (w553964 (a.step r) - w553964 (a.step t)) := by
    intro r hr hr0
    have w098450 : a.step t ≤ a.step r := a.anti hr.le
    have w224255 : b.step (-r) ≤ B' := le_iSup₂_of_le (-r) (neg_lt_neg hr) le_rfl
    have sub : U.v945542 e ≤ U ⊔ (a.step r ⊓ B') := by
      rintro _ ⟨u, hu, rfl⟩
      rw [(h.w023243 U).1 hU r hr0] at hu
      obtain ⟨u1, hu1, w780697, hu2, rfl⟩ := Submodule.mem_sup.1 hu
      have w475049 := congrFun (kill w780697 (w224255 hu2.2))
      have e1 : (fun i => e.1 ((u1 + w780697) i)) = u1 - (u1 - fun i => e.1 (u1 i)) := funext fun i => by
        have := w475049 i; simp only [Pi.add_apply, map_add, Pi.sub_apply, Pi.zero_apply] at this ⊢
        rw [this]; abel
      show (fun i => e.1 ((u1 + w780697) i)) ∈ (U ⊔ a.step r ⊓ B').1
      rw [e1]
      exact Submodule.sub_mem_sup hu1.1
        ⟨Submodule.sub_mem _ hu1.2 (w098450 (w105405 u1)), by convert w163393 u1 using 1⟩
    have hs : a.step t ⊔ a.step r ⊓ B' = a.step r := by
      rw [inf_comm, ← sup_inf_assoc_of_le _ w098450, (h.w497637 t).sup_eq_top, top_inf_eq]
    have m := w863387 (a.step t) (a.step r ⊓ B')
    rw [← inf_assoc, inf_eq_left.2 w098450, (h.w497637 t).inf_eq_bot, w629957, hs] at m
    linarith [w617414 U (a.step r ⊓ B'), w367611.monotone (sup_le le_sup_left sub)]
  have w236555 : ∃ᶠ r in 𝓝[<] t, a.v008408 {r} = 0 := Filter.frequently_iff.2 fun hV => by
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hV
    obtain ⟨r, hr, hlr, w098450⟩ :=
      (MeasureTheory.Measure.dense_of_ae (w560912.w047084.w419733 a)).exists_between hl
    exact ⟨r, hsub ⟨hlr, w098450⟩, hr⟩
  suffices hle : w553964 (U ⊔ U.v945542 e) ≤ w553964 U from
    le_sup_right.trans (w481802 le_sup_left hle).symm.le
  by_contra! hlt
  have ev := ((w560912.w945007 a t).sub_const (val (a.step t))).eventually
    (Iio_mem_nhds (show _ < w553964 (U ⊔ U.v945542 e) - w553964 U by rw [sub_self]; exact sub_pos.2 hlt))
  obtain ⟨r, hr0, w573582, hr⟩ := (w236555.and_eventually (ev.and self_mem_nhdsWithin)).exists
  simp only [w230914] at w573582
  linarith [bound r hr hr0]

theorem w870834 {c c' : M.Sub Unit} (h : c' ≤ c) {e : M.tov747052.w775052} (he : e * e = e)
    (image : v945542 e ⊤ = c') {S T : M.Sub ι} (hS : S.v945542 e ≤ S) (hT : T.v945542 e ≤ T) :
    w991543 h ι S ⊓ w991543 h ι T = w991543 h ι (S ⊓ T) := by
  have hE : (⊤ : M.Sub ι).v945542 e = c'.pow ι := by rw [← w594939, Sub.w391330, image]
  have fix : ∀ x : ι → M.W, x ∈ (c'.pow ι).1 → (fun i => e.1 (x i)) = x := fun x hx =>
    funext ((w275936 he).1 (hE ▸ hx))
  have w397966 : ∀ x : ι → M.W, (fun i => e.1 (x i)) ∈ (c'.pow ι).1 := fun x => hE ▸ ⟨x, trivial, rfl⟩
  have part : ∀ X : M.Sub ι, X.v945542 e ≤ X → ∀ z : ι → M.W, z ∈ (X ⊓ c.pow ι ⊔ c'.pow ι).1 →
      (z - fun i => e.1 (z i)) ∈ (X ⊓ c.pow ι).1 := by
    intro X hX z hz
    obtain ⟨s, hs, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
    have w718680 : ((s + b) - fun i => e.1 ((s + b) i)) = s - fun i => e.1 (s i) := funext fun i => by
      have hi := congrFun (fix b hb) i
      simp only [Pi.add_apply, Pi.sub_apply, map_add] at hi ⊢; rw [hi]; abel
    rw [w718680]
    exact Submodule.sub_mem _ hs ⟨hX ⟨s, hs.1, rfl⟩, w671133 h (w397966 s)⟩
  have norm : ∀ X : M.Sub ι, w991543 h ι X = w991543 h ι (X ⊓ c.pow ι ⊔ c'.pow ι) := fun X =>
    le_antisymm ((w122591 h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right)))
      ((w122591 h).2 inf_le_left)
  refine le_antisymm ?_ (le_inf ((w991543 h ι).monotone inf_le_left)
      ((w991543 h ι).monotone inf_le_right))
  rw [norm S, norm T, ← w965844 h le_sup_right, w122591]
  intro z hz
  have h1 := part S hS z hz.1.1
  rw [← sub_add_cancel z fun i => e.1 (z i)]
  exact Submodule.add_mem_sup ⟨⟨h1.1, (part T hT z hz.1.2).1⟩, h1.2⟩ (w397966 z)

theorem w797580 (h : w560912.w880964 a b) (C : M.w392143)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ t, C.c j = a.step t)
    {S T : M.Sub ι} (hS : v916798 a b S) (hT : v916798 a b T) : w553964 (C.w911254 ι S ⊓ C.w911254 ι T) =
        w553964 (S ⊓ T) := by
  have w189907 : ∀ j : Fin C.n, w991543 (C.w405602 j) ι S ⊓ w991543 (C.w405602 j) ι T =
      w991543 (C.w405602 j) ι (S ⊓ T) := fun j => by
    rcases hC j.succ with e | e | ⟨t, e⟩
    · exact w870834 _ (mul_one 1) (by rw [Sub.w830938, e]) (Sub.w830938 S).le
        (Sub.w830938 T).le
    · exact w870834 _ (mul_zero 0) (by rw [Sub.w661116, e])
        ((Sub.w661116 S).trans_le bot_le) ((Sub.w661116 T).trans_le bot_le)
    · obtain ⟨f, hf, im⟩ := w621171 h t
      exact w870834 _ hf.1 (im.trans e.symm) (hS f hf) (hT f hf)
  have := C.w797580 (S ⊓ T) (S ⊓ T)
  simp only [inf_idem] at this
  rw [C.w797580, Finset.sum_congr rfl fun j _ => by rw [w189907 j], ← this]
  exact C.w954380.w554937 ι (S ⊓ T)

theorem w109997 (a : M.F) :
    ∃ (N : w322504.{0} K) (d : w976979 M N) (a' : N.F), w344565 d a a' ∧
    ∀ b, w560912.w880964 a b → ∀ (ι : Type) [Fintype ι] (S T : M.Sub ι), v916798 a b S → v916798 a b T →
      d.w779923 ι (S ⊔ T) = d.w779923 ι S ⊔ d.w779923 ι T := by
  obtain ⟨C, 𝒰, N, U, a', -, hC, -, w779923, -⟩ := w733367 M a
      (w696799.triv Unit M) fun _ => rfl
  refine ⟨N, _, a', w779923, fun b h ι _ S T hS hT => ?_⟩
  rw [U.w258618, U.w258618, U.w258618, ← U.w620613]
  congr 1; funext i
  show (C i).w911254 ι (S ⊔ T) = (C i).w911254 ι S ⊔ (C i).w911254 ι T
  have l := fun X => (C i).w954380.w554937 ι X
  refine (w481802 (sup_le ((C i).w911254 ι |>.mono le_sup_left)
    ((C i).w911254 ι |>.mono le_sup_right)) ?_).symm
  have := w863387 ((C i).w911254 ι S) ((C i).w911254 ι T); have := w863387 S T
  have := l (S ⊔ T); have := l S; have := l T; have := w797580 h (C i) (hC i) hS hT
  change w553964 ((C i).w911254 ι (S ⊔ T)) ≤ _
  simp only [w392143.w954380] at *
  linarith

theorem w742829 {v : ι → K} (w573381 : v ≠ 0) (U : M.Sub Unit) : w553964 (M := M) (U.v345744 v) = w553964 U := by
  refine w669972 (bot_unique fun x hx => ?_) U
  obtain ⟨i, hi⟩ := Function.ne_iff.1 w573381
  have h := congrFun (show v089970 M.W _ x = 0 from hx) i
  simp [w830422] at h; show x = 0; funext u; exact h.resolve_left hi

theorem w693407 (d : w976979 M N) (v : ι → K) (U : M.Sub Unit) : d.w779923 ι (U.v345744 v) =
    (d.w779923 Unit U).v345744 v := by
  by_cases w573381 : v = 0
  · have h0 : ∀ {P : w322504.{0} K} (W : P.Sub Unit), W.v345744 v = ⊥ := fun W => bot_unique fun x hx => by
      obtain ⟨w, -, rfl⟩ := w972515.1 hx; show _ = 0; funext i; simp [w573381]
    rw [h0, h0, d.w119263]
  exact (w481802 (d.map_le _ U)
      ((le_of_eq (by rw [← v345744, ← v345744, w742829 w573381, d.w554937, d.w554937, w742829 w573381])))).symm

section Sum

variable {d : w976979 M N}
  (sup : ∀ S T : M.Sub ι, v916798 a b S → v916798 a b T → d.w779923 ι (S ⊔ T) = d.w779923 ι S ⊔ d.w779923 ι T)

include sup

theorem w820406 {κ : Type} [Fintype κ] (v : κ → ι → K) {U : κ → M.Sub Unit}
    (hU : ∀ i, w560912.w911999 a b (U i)) :
    v916798 a b (⨆ i, (U i).v345744 (v i) : M.Sub ι) ∧
      d.w779923 ι (⨆ i, (U i).v345744 (v i)) = ⨆ i, ((d.w779923 Unit (U i)).v345744 (v i) : N.Sub ι) := by
  classical
  have key : ∀ s : Finset κ, v916798 a b (s.sup fun i => (U i).v345744 (v i)) ∧
      d.w779923 ι (s.sup fun i => (U i).v345744 (v i)) = s.sup fun i =>
          ((d.w779923 Unit (U i)).v345744 (v i) : N.Sub ι) := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨w270464, d.w119263⟩
    | insert j s hj ih =>
      rw [Finset.sup_insert, Finset.sup_insert]
      exact ⟨(w897183 _ (hU j)).v479243 ih.1, by rw [sup _ _ (w897183 _ (hU j)) ih.1, ih.2, w693407]⟩
  simpa only [← Finset.sup_univ_eq_iSup] using key Finset.univ

end Sum

section w265480

variable {d : w976979 M N} {a' : N.F} (w779923 : w344565 d a a') (h : w560912.w880964 a b)

include w779923 h

theorem w972831 : d.w392085 b = a' := by
  have h' := d.w996781 h (w779923.w609940 (by
    rw [show a ⊞₂ b = 0 from h, w087532, h.w860340 (w560912.w880964.w472739 h)]; ring))
  exact w779923.w224517.v193183 (w779923.w990904 b) w779923.w224517.w190929 (Eq.trans h'.symm (Eq.symm w779923.w224517.symm))

theorem w766564 {y : M.F} (hy : w560912.w746031 a b y) : d.w392085 (y ⊞₂ b) = d.w392085 y ⊞₂ a' := by
  rw [d.w939713 (by rw [w972831 w779923 h, w779923.w224517.w860340 (w779923.w990904 y), w779923.w360990, h.w860340 hy]),
    w972831 w779923 h]

end w265480

theorem w855575 {a b b' : M.F} (h : w560912.w880964 a b) (h' : w560912.w880964 a b')
    {ρ κ κ' : Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x : κ → M.F) (y : κ' → M.F) (hx : ∀ i, w560912.w746031 a b (x i) ∧ w560912.w746031 a b' (x i))
    (hy : ∀ k, w560912.w746031 a b (y k) ∧ w560912.w746031 a b' (y k)) (v : κ → ρ → K) (v' : κ' → ρ → K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    w553964 (M := M) ((⨆ i, v345744 (v i) ((x i).step (α i))) ⊔ (⨆ k, v345744 (v' k) ((y k ⊞₂ b).step (β k)))) =
    w553964 (M := M) ((⨆ i, v345744 (v i) ((x i).step (α i))) ⊔
             (⨆ k, v345744 (v' k) ((y k ⊞₂ b').step (β k)))) := by
  obtain ⟨N, d, a', w779923, sup⟩ := w109997 a
  have side : ∀ c, w560912.w880964 a c → (∀ i, w560912.w746031 a c (x i)) → (∀ k, w560912.w746031 a c (y k)) →
      w553964 (M := M) ((⨆ i, v345744 (v i) ((x i).step (α i))) ⊔
               (⨆ k, v345744 (v' k) ((y k ⊞₂ c).step (β k)))) =
      w553964 (M := N) ((⨆ i, v345744 (v i) ((d.w392085 (x i)).step (α i))) ⊔
        (⨆ k, v345744 (v' k) ((d.w392085 (y k) ⊞₂ a').step (β k)))) := by
    intro c hc hxc hyc
    have hX := w820406 (sup c hc ρ) v (U := fun i => (x i).step (α i)) fun i => hxc i _
    have hY := w820406 (sup c hc ρ) v' (U := fun k => (y k ⊞₂ c).step (β k))
      fun k => hc.w867545 (hyc k) hc.w190929 _
    rw [← d.w554937, sup c hc ρ _ _ hX.1 hY.1, hX.2, hY.2]
    congr 2; exact iSup_congr fun k => by rw [← w766564 w779923 hc (hyc k), w976979.w120855]
  rw [side b h (fun i => (hx i).1) (fun k => (hy k).1), side b' h' (fun i => (hx i).2)
      (fun k => (hy k).2)]

end w357961.w080701.w839857
