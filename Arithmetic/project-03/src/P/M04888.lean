module
public import P.M03602
import P.M74322
import P.M19233

noncomputable section

namespace w439130.w611278

open MvPolynomial w344511

open Encodable in
private theorem w879244 (hcomplete : w327527) (x : ℕ × List w310290) :
    ∃ k : ℕ, w683990 x.1 x.2 ((decode k).getD default) = true := by
  obtain ⟨c, hc⟩ := hcomplete x.1 x.2
  exact ⟨encode c, by simpa [encodek] using hc⟩

open Encodable in
private def w918085 (hcomplete : w327527) (x : ℕ × List w310290) : w364740 :=
  (decode (Nat.find (w879244 hcomplete x))).getD default

private theorem w037654 (hcomplete : w327527) (x : ℕ × List w310290) :
    w683990 x.1 x.2 (w918085 hcomplete x) = true :=
  Nat.find_spec (w879244 hcomplete x)

open Encodable in
private theorem w334154 (hcomplete : w327527) (hcomp : w881590) :
    Computable (w918085 hcomplete) := by
  have hpred : ComputablePred fun p : (ℕ × List w310290) × ℕ =>
      w683990 p.1.1 p.1.2 ((decode p.2).getD default) = true :=
    ComputablePred.computable_iff.2 ⟨_, hcomp.1.comp (Computable.pair
      (Computable.fst.comp Computable.fst) (Computable.pair (Computable.snd.comp Computable.fst)
        (Computable.option_getD (Computable.decode.comp Computable.snd)
          (Computable.const default)))), rfl⟩
  exact Computable.option_getD (Computable.decode.comp (Computable.find hpred
    (w879244 hcomplete))) (Computable.const default)

private def w030436 (f : ℕ → ℕ) (N : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => max acc (f i)) N

private theorem w118814 (f : ℕ → ℕ) : ∀ {N i : ℕ}, i < N → f i ≤ w030436 f N
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, i, h => by
    change f i ≤ max (w030436 f N) (f N)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact (w118814 f h).trans (le_max_left _ _)
    · exact le_max_right _ _

private theorem w489890 {f : ℕ → ℕ → ℕ} {N : ℕ → ℕ} (hf : Computable₂ f)
    (hN : Computable N) : Computable fun s => w030436 (f s) (N s) :=
  Computable.nat_rec hN (Computable.const 0)
    ((Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂)

private def w656909 (s i : ℕ) : ℕ × List w310290 := (w538280 s).getD i default

private theorem w791151 : Computable₂ w656909 :=
  ((Primrec.list_getD default).comp (w763484.comp Primrec.fst)
    Primrec.snd).to_comp.to₂

private def w507440 (hcomplete : w327527) (s : ℕ) : ℕ :=
  w030436 (fun i => (w918085 hcomplete (w656909 s i)).1.length) (w538280 s).length

private def w900253 (hcomplete : w327527) (s : ℕ) : ℕ :=
  w030436 (fun i => w642404 (w656909 s i).1 (w918085 hcomplete (w656909 s i)))
    (w538280 s).length + s + 1

private theorem w970248 (hcomplete : w327527)
    (hcomp : w881590) :
    Computable (w507440 hcomplete) := by
  have hf : Computable₂ fun s i => (w918085 hcomplete (w656909 s i)).1.length :=
    (Computable.list_length.comp (Computable.fst.comp ((w334154 hcomplete hcomp).comp
      w791151))).to₂
  have hN : Computable fun s => (w538280 s).length :=
    Computable.list_length.comp w763484.to_comp
  exact w489890 hf hN

private theorem w822303 (hcomplete : w327527)
    (hcomp : w881590) :
    Computable (w900253 hcomplete) := by
  have hf : Computable₂ fun s i =>
      w642404 (w656909 s i).1 (w918085 hcomplete (w656909 s i)) :=
    (hcomp.2.comp (Computable.pair (Computable.fst.comp w791151)
      ((w334154 hcomplete hcomp).comp w791151))).to₂
  have hN : Computable fun s => (w538280 s).length :=
    Computable.list_length.comp w763484.to_comp
  have hmax := w489890 hf hN
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hmax Computable.id)
    (Computable.const 1)

private theorem w888144 {α : Type} [Fintype α] [DecidableEq α] {V : v897773 α}
    {s t : ℕ} (h : V.w016848 s) (hst : s ≤ t) : V.w016848 t := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hst' : (s : ℤ) ≤ t := by exact_mod_cast hst
  exact ⟨h1.trans hst, fun i => ⟨(h2 i).1.trans hst, fun a => ((h2 i).2 a).trans hst'⟩,
    h3.trans hst, fun a => (h4 a).trans hst'⟩

private def w097038 {ι κ : Type} {n : ℕ} (eι : ι ≃ Fin n) {k : ℕ} (w977435 : κ ≃ Fin k)
    (ρ : κ → MvPolynomial ι ℤ) : List w310290 :=
  List.ofFn fun j => w086542 (rename eι (ρ (w977435.symm j)))

private theorem w329621 {ι κ : Type} {n : ℕ} (eι : ι ≃ Fin n) {k : ℕ} (w977435 : κ ≃ Fin k)
    (ρ : κ → MvPolynomial ι ℤ) (j : Fin (w097038 eι w977435 ρ).length) :
    ((w097038 eι w977435 ρ).get j).v324270 n =
      rename eι (ρ (w977435.symm (Fin.cast (by simp [w097038]) j))) := by
  have := List.get_ofFn (fun j => w086542 (rename eι (ρ (w977435.symm j)))) j
  rw [show (w097038 eι w977435 ρ).get j = _ from this, w497824]
  rfl

private theorem w330601 {ι κ : Type} [Fintype ι] [Fintype κ]
    (eι : ι ≃ Fin (Fintype.card ι)) (w977435 : κ ≃ Fin (Fintype.card κ))
    (ρ : κ → MvPolynomial ι ℤ) {s : ℕ}
    (hρ : w299498 ρ s) : (Fintype.card ι, w097038 eι w977435 ρ) ∈ w538280 s := by
  obtain ⟨hι, hκ, w795580⟩ := hρ
  refine w928019 hι (by simpa [w097038] using hκ) ?_
  intro c hc
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hc
  refine w811197 _ fun d hd => ⟨fun i => ?_, ?_⟩
  · exact ((monomial_le_degreeOf i hd).trans (degreeOf_le_totalDegree _ _)).trans
      ((totalDegree_rename_le _ _).trans (w795580 _).1)
  · exact w862624 eι.injective (w795580 _).2 d

private def w076610 {α : Type} {L : ℕ} (d : α) (f : Fin L → α) (m : ℕ) (t : Fin m) : α :=
  if h : (t : ℕ) < L then f ⟨t, h⟩ else d

private theorem w209618 {α : Type} {L : ℕ} (d : α) (f : Fin L → α) {m : ℕ} (t : Fin m)
    (h : (t : ℕ) < L) : w076610 d f m t = f ⟨t, h⟩ := by
  simp [w076610, h]

private theorem w628677 {α : Type} {L : ℕ} (d : α) (f : Fin L → α) {m : ℕ}
    (t : Fin m)
    (h : ¬(t : ℕ) < L) : w076610 d f m t = d := by
  simp [w076610, h]

private theorem w102881 {α : Type} {L : ℕ} (d : α) (f : Fin L → α) {m : ℕ} (w169742 : L ≤ m)
    (t : Fin L) : w076610 d f m (Fin.castLE w169742 t) = f t := by
  simp [w076610]

public theorem w694105 :
    w657719 := by
  intro w480939 hcomplete hcomp
  refine ⟨w507440 hcomplete, w900253 hcomplete, w970248 hcomplete hcomp,
    w822303 hcomplete hcomp, ?_⟩
  intro ι κ _ _ _ ρ s hρ
  set n := Fintype.card ι
  let eι : ι ≃ Fin n := Fintype.equivFin ι
  let w977435 : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  have hmem : (n, w097038 eι w977435 ρ) ∈ w538280 s := w330601 eι w977435 ρ hρ
  obtain ⟨i, hi, w515234⟩ :
      ∃ i < (w538280 s).length, w656909 s i = (n, w097038 eι w977435 ρ) := by
    obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.1 hmem
    exact ⟨i, hi, by rw [w656909, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some, h]⟩
  set c := w918085 hcomplete (n, w097038 eι w977435 ρ) with hc
  have w512059 : w683990 n (w097038 eι w977435 ρ) c = true :=
    w037654 hcomplete (n, w097038 eι w977435 ρ)
  have hlen : c.1.length ≤ w507440 hcomplete s := by
    have := w118814 (fun i => (w918085 hcomplete (w656909 s i)).1.length) hi
    simpa [w507440, w515234] using this
  have hsize : w642404 n c ≤ w900253 hcomplete s := by
    have := w118814
      (fun i => w642404 (w656909 s i).1 (w918085 hcomplete (w656909 s i))) hi
    simp only [w515234] at this
    rw [← hc] at this
    unfold w900253
    omega
  have hcard : Fintype.card (Option ι) + 1 ≤ w900253 hcomplete s + 1 := by
    have := hρ.1
    simp only [Fintype.card_option]
    unfold w900253
    omega
  obtain ⟨V, lam, hV, w547959, hcover⟩ := w480939 n (w097038 eι w977435 ρ) c w512059
  let E : Fin (n + 1) ≃ Option ι := finSuccEquivLast.trans (Equiv.optionCongr eι.symm)
  have w609535 : ∀ l : Fin n, E (Fin.castSucc l) = some (eι.symm l) := fun l => by
    change Equiv.optionCongr eι.symm (finSuccEquivLast (Fin.castSucc l)) = _
    rw [finSuccEquivLast_castSucc]
    rfl
  have w039337 : E (Fin.last n) = none := by
    change Equiv.optionCongr eι.symm (finSuccEquivLast (Fin.last n)) = _
    rw [finSuccEquivLast_last]
    rfl
  have w406710 : ((w642404 n c : ℕ) : ℤ) ≤ w900253 hcomplete s := by exact_mod_cast hsize
  refine ⟨w076610 (v897773.w318007 ι) (fun t => (V t).w761232 E) _,
    w076610 0 (fun t l => lam t (eι l)) _, ?_, ?_, ?_⟩
  · intro t
    by_cases h : (t : ℕ) < c.1.length
    · rw [w209618 _ _ _ h, w209618 _ _ _ h]
      obtain ⟨h1, h2, h3⟩ := hV ⟨t, h⟩
      exact ⟨(V _).w368794 E h1,
        w888144 ((V _).w859974 E h2) hsize, fun l => (h3 _).trans w406710⟩
    · rw [w628677 _ _ _ h, w628677 _ _ _ h]
      refine ⟨v897773.w772867 ι,
        v897773.w672241 ι ?_, fun l => by simp⟩
      simpa using hcard
  · intro t j
    by_cases h : (t : ℕ) < c.1.length
    · rw [w209618 _ _ _ h]
      have hj := w547959 ⟨t, h⟩ (Fin.cast (by simp [w097038]) (w977435 j))
      have w994600 := (V ⟨t, h⟩).w626483 E hj
      have w724196 : rename E ((V ⟨t, h⟩).Δ * rename Fin.castSucc
          (((w097038 eι w977435 ρ).get (Fin.cast (by simp [w097038]) (w977435 j))).v324270 n)) =
          ((V ⟨t, h⟩).w761232 E).Δ * rename some (ρ j) := by
        rw [w329621, map_mul]
        congr 1
        rw [rename_rename, rename_rename]
        simp only [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
        have w990265 : (⇑E ∘ Fin.castSucc) ∘ ⇑eι = some := by
          funext l
          simp [w609535, eι]
        rw [w990265]
      rwa [w724196] at w994600
    · rw [w628677 _ _ _ h]
      simp [v897773.w318007]
  · intro K _ _ x hx
    have hx' : ∀ j : Fin (w097038 eι w977435 ρ).length,
        aeval (x ∘ eι.symm) (((w097038 eι w977435 ρ).get j).v324270 n) = 0 := by
      intro j
      rw [w329621, aeval_rename]
      have : (x ∘ eι.symm) ∘ eι = x := by funext l; simp
      rw [this]
      exact hx _
    obtain ⟨t₀, h1, h2⟩ := hcover K (x ∘ eι.symm) hx'
    have w167635 : (fun o : Option ι => o.elim (∑ l, ((lam t₀ (eι l) : ℤ) : K) * x l) x) ∘ E =
        Fin.lastCases (∑ l, (lam t₀ l : K) * (x ∘ eι.symm) l) (x ∘ eι.symm) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Function.comp_apply, w039337, Option.elim_none, Fin.lastCases_last]
        rw [← Equiv.sum_comp eι.symm]
        simp
      · simp [w609535]
    refine ⟨Fin.castLE hlen t₀, ?_, ?_⟩
    · rw [w102881 _ _ hlen, w102881 _ _ hlen]
      rintro ⟨_, hi⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hi
      have := (V t₀).w862133 E ⟨y, hy⟩
      simp only [Equiv.coe_toEmbedding] at this ⊢
      rw [this, aeval_rename, w167635]
      exact h1 _
    · rw [w102881 _ _ hlen, w102881 _ _ hlen]
      change aeval _ (rename E (V t₀).Δ) ≠ 0
      rw [aeval_rename, w167635]
      exact h2

end w439130.w611278
