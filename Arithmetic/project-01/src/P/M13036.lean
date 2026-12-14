import P.M20653
import P.M31542
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w546555
open MvPolynomial hiding funext
open Module
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (w687479 w704041 w042895)
noncomputable section

theorem w251420 {p q : ℕ → Prop} (h : (∀ᶠ n in w769829, p n) → ∀ᶠ n in w769829, q n) : ∀ᶠ n in w769829, p n → q n :=
  Ultrafilter.eventually_imp.2 h
namespace v623521
variable {δ : ℕ} (S : v623521 δ) {τ τ' : Type}
theorem w374055 {R : Finset (MvPolynomial w248617 S.v760515)} {y : Fin 3 → Q} {s : Fin 2 → Q} :
    w430761 R y s ↔ ∀ᶠ n in w769829, w914793 R (S.v888293 n) (v821038 n y) (v821038 n s) := by
  unfold w914793
  rw [eventually_all_finset]
  refine forall₂_congr fun P _ => S.v754373.trans (eventually_congr (.of_forall fun n => ?_))
  rw [show v821038 n (Sum.elim y s) = Sum.elim (v821038 n y) (v821038 n s) from funext fun i => by cases i <;> rfl]
theorem w414726 [Finite τ'] (y : τ → Q) (A : τ' → MvPolynomial τ S.v760515) :
    ∀ᶠ n in w769829, v821038 n (fun i => aeval y (A i)) = fun i => eval (v821038 n y) (S.v888293 n (A i)) :=
  (eventually_all.2 fun i => S.w819413 y (A i)).mono fun _ => funext
theorem w354995 {G : MvPolynomial τ S.v760515} {n : ℕ} {F : IntermediateField ℚ w687479}
    (h : ∀ a ∈ G.coeffs, w460362 (a : Q) n ∈ F) (α : τ →₀ ℕ) : (S.v888293 n G).coeff α ∈ F := by
  rw [v888293, w270677]
  split_ifs with q
  · rw [coeff_map]
    exact h _ (coeff_mem_coeffs α fun z => mem_support_iff.1 q (by rw [coeff_map, z, map_zero]))
  · exact zero_mem _
theorem w536127 {P : MvPolynomial w248617 S.v760515} {e : ℕ × ℕ} (h : w888657 P e) (n : ℕ) : w888657 (S.v888293 n P) e :=
  fun _ a => h.map (algebraMap S.v760515 Q) (w149641 a)
theorem w296547 (n : ℕ) (j : ℤ) (t : Fin 2 → (S.d n).K) (i : w248617) :
    Sum.elim (v749107 (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t) i ∈ (S.d n).σ.range := by
  cases i
  exacts [⟨_, (w011741 _ _ _).symm⟩, ⟨_, rfl⟩]
end v623521

theorem w800963 : w933923 := fun pp δ S f hf j l ψ R A e w255345 hA hY => by
  classical
  obtain ⟨B, k, pre⟩ := w491804 pp w255345.pos.2
  choose! w188036 hP using w255345.w921870
  obtain ⟨c, E, ext, mem⟩ := S.fin (Finset.univ.biUnion fun i : Fin 2 => (ψ.F i).coeffs ∪ (A i).coeffs)
  obtain ⟨n₀, num⟩ := w982372 (R.sup fun P => (w188036 P).1) B c k e.1 e.2
  have h0 : ∀ y : Fin 3 → Q, ∀ᶠ n in w769829, v821038 n ((f.pow l).v987712 y) = ((S.d n).f.up (S.d n).σ)^[l] (v821038 n y) := fun y =>
    ((S.w414726 y (f.pow l).F).and (hf.pow l)).mono fun _ a => a.1.trans (a.2 _)
  have h1 : ∀ᶠ n in w769829, ∀ z : w248617 → w687479, w914793 R (S.v888293 n) (z ∘ .inl) (z ∘ .inr) →
      w914793 R (S.v888293 n) (((S.d n).f.up (S.d n).σ)^[l] (z ∘ .inl)) fun i => eval (z ∘ .inr) (S.v888293 n (ψ.F i)) :=
    w601926 fun z : w248617 → Q => w251420 fun q => by
      filter_upwards [S.w374055.1 (w255345.w979657 (z ∘ .inl) (z ∘ .inr) (S.w374055.2 q)), h0 (z ∘ .inl),
        S.w414726 (z ∘ .inr) ψ.F] with n a b c
      exact (congrArg₂ (w914793 R (S.v888293 n)) b c).mp a
  have h2 : ∀ᶠ n in w769829, ∀ z : w248617 → w687479, (∀ s, w914793 R (S.v888293 n) (((S.d n).f.up (S.d n).σ)^[l] (z ∘ .inl)) s) →
      w914793 R (S.v888293 n) (z ∘ .inl) (z ∘ .inr) := w601926 fun z : w248617 → Q => w251420 fun q =>
    S.w374055.1 (w255345.base' (z ∘ .inl) (z ∘ .inr) fun s => S.w374055.2 ((q.and (h0 (z ∘ .inl))).mono fun n a =>
      (congrArg (w914793 R (S.v888293 n) · _) a.2).mpr (a.1 _)))
  have h3 : ∀ᶠ n in w769829, ∀ s : Fin 2 → w687479, (∀ i, eval s (S.v888293 n (ψ.F i)) = 0) → s = 0 :=
    w601926 fun s : Fin 2 → Q => w251420 fun q => by
      obtain rfl : s = 0 := by_contra fun s0 => ψ.w585018 s0 (funext fun i =>
        S.v754373.2 (q.mono fun _ a => a i))
      exact w208315.mono fun _ a => funext fun _ => a
  have h4 : ∀ᶠ n in w769829, ∀ z : w248617 → w687479, (∃ t ∈ (S.d n).C.X (S.w499190 n j),
      z = Sum.elim (v749107 (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t)) →
      w914793 R (S.v888293 n) (z ∘ .inl) fun i => eval z (S.v888293 n (A i)) := w601926 fun z : w248617 → Q => w251420 fun q => by
    let z' : w248617 → S.v760515 := fun i => ⟨z i, S.w546096 (q.mono fun n ⟨t, _, a⟩ => by
      have := S.w296547 n j t i
      rwa [← a] at this)⟩
    have w := (w238921 (L := Q)).2 (hY z' q)
    rw [show (fun i => algebraMap S.v760515 Q (eval z' (A i))) = fun i => aeval z (A i) from
      funext fun i => S.v063837 z' (A i)] at w
    exact ((S.w374055.1 w).and (S.w414726 z A)).mono fun n a => (congrArg (w914793 R (S.v888293 n) _) a.2).mp a.1
  have key : ∀ᶠ n in w769829, (∀ t s, w914793 R (S.v888293 n) (v749107 (S.ι n j) t) s) ∨ ∃ c : Fin 2 → w687479, c ≠ 0 ∧
      ∀ t : Fin 2 → w687479, ∑ i, c i * eval (Sum.elim (v749107 (S.ι n j) t) t) (S.v888293 n (A i)) = 0 := by
    filter_upwards [h1, h2, h3, h4, ext, mem, S.w381502 j 0, w399698 n₀] with n h1 h2 h3 h4 ext mem w499190 ge
    obtain ⟨T, card, w744651, hT⟩ := pre (E n).F (algebraMap _ w687479) (fun i => S.v888293 n (ψ.F i))
      (fun i => S.w812942 (ψ.hom i) n) h3 fun i α => ⟨⟨_, S.w354995 (fun a q => mem a (Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ _, Finset.mem_union_left _ q⟩)) α⟩, rfl⟩
    have le : S.w499190 n j ≤ 3 * (S.d n).J := by omega
    rw [show (S.d n).f.up (S.d n).σ = ((S.d n).f.v207258.map (S.d n).σ).v089970 from
      funext fun y => funext fun i => (eval_map _ _ _).symm] at h1 h2
    refine w280832 ((S.d n).f.v207258.map (S.d n).σ) (S.v780494 n j).hom.1 ((w611470 (S.d n).σ).2 ((S.d n).C.gen _ le).1) w255345.pos.1 ?_
      (fun P r => ⟨w188036 P, Finset.le_sup (f := fun P => (w188036 P).1) r, S.w536127 (hP P r) n⟩)
      (ψ := fun s i => eval s (S.v888293 n (ψ.F i))) (fun y s => h1 (Sum.elim y s)) (fun y s => h2 (Sum.elim y s))
      (fun i => S.w536127 (hA i) n) w744651 ?_
      (num n ge _ _ _ _ _ finrank_pos (S.d n).v207317 ((S.d n).C.le _ le) ext.2 card)
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨t0, a, b, c, lt, q⟩ := ((S.d n).C.gen _ le).2 t ht
      refine ⟨fun z => t0 (funext fun i => (map_eq_zero (S.d n).σ).1 (congrFun ((S.v780494 n j).nz _ (congrFun z)) i)),
        a, b - a, (S.d n).σ c, by omega, ?_⟩
      have w855738 : v749107 (S.ι n j) ((S.d n).σ ∘ t) = (S.d n).σ ∘ fun i => eval t (((S.d n).C.C (S.w499190 n j)).ι i) :=
        funext fun i => w011741 _ _ _
      have it := fun a => (congrArg _ w855738).trans (w744268 (S.d n).f.v207258 (S.d n).σ a _)
      rw [Nat.add_sub_cancel' lt.le]
      exact (it b).trans ((congrArg ((S.d n).σ ∘ ·) q).trans ((w768273 _ c _).trans
        (congrArg ((S.d n).σ c • ·) (it a).symm)))
    · rintro _ ⟨t, ht, rfl⟩
      have a1 := h4 _ ⟨t, ht, rfl⟩
      rw [Sum.elim_comp_inl] at a1
      have a2 : ∀ i, eval (Sum.elim (v749107 (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t)) (S.v888293 n (A i)) ∈ (E n).F :=
        fun i => eval_mem (fun α _ => S.w354995 (fun a q => mem a
          (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _ q⟩)) α)
            fun i => (S.w296547 n j t i).elim fun x e => by rw [← e]; exact ext.1 x
      exact ⟨a1, hT _ fun i => ⟨⟨_, a2 i⟩, rfl⟩⟩
  rcases Ultrafilter.eventually_or.1 key with q | q
  · refine .inl fun z hz s => (w238921 (L := Q)).1 (S.w374055.2 ((q.and hz).mono fun n ⟨a, t, _, b⟩ => ?_))
    exact (congrArg (w914793 R (S.v888293 n) · _) (funext fun i => congrFun b (.inl i))).mpr (a _ _)
  obtain ⟨c, hc⟩ := q.choice
  obtain ⟨c' : Fin 2 → Q, e'⟩ := w020240 c
  refine .inr (w913878 (algebraMap S.v760515 Q) (fun z i => eval z (A i)) (c := c') (fun z => ?_) fun z hz => ?_)
  · subst z
    obtain ⟨n, ⟨a, b⟩, d⟩ := ((hc.and e').and (w208315 (K := w687479))).exists
    exact a.1 (b.symm.trans (funext fun _ => d))
  rw [Fin.sum_univ_two, show algebraMap S.v760515 Q (eval z (A 0)) = _ from S.v063837 z _,
    show algebraMap S.v760515 Q (eval z (A 1)) = _ from S.v063837 z _]
  generalize hw : (fun i => (z i : Q)) = w
  refine w185373.2 ?_
  filter_upwards [hc, e', hz, w585212 (c' 0 * aeval w (A 0)) (c' 1 * aeval w (A 1)), w256264 (c' 0) (aeval w (A 0)),
    w256264 (c' 1) (aeval w (A 1)), S.w819413 w (A 0), S.w819413 w (A 1)] with n a b ⟨t, _, d⟩ r1 r2 w080042 w773159 w126696
  have := a.2 ((S.d n).σ ∘ t)
  rw [Fin.sum_univ_two, ← b, ← d, hw] at this
  exact r1.trans ((congrArg₂ (· + ·) (r2.trans (congrArg _ w773159)) (w080042.trans (congrArg _ w126696))).trans this)

end
end w901613.w546555
