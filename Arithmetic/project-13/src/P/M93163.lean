module

public import P.M88508

@[expose] public section

namespace w357961.v810778.w830823
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι : Type} {T s s' : ℕ}

lemma w970593 {B : Type} [Fintype B] {p : (v188849 T → ι ⊕ B → F) → Prop} {q : (v188849 T → ι → F) → Prop}
    (h : w851932 s fun x => v777704 (p x)) (f : (v188849 T → ι → F) → v188849 T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : w851932 (card B + s) fun x => v777704 (q x) :=
  w322627 (w256543 h) le_rfl fun x => (v810778.w285766.w963056 _ (e x)).symm

lemma w997092 {p q : (v188849 T → ι → F) → Prop} (h : w851932 s fun x => v777704 (p x)) (h' : w851932 s' fun x => v777704 (q x)) :
    w851932 (s + s') fun x => v777704 (p x ∧ q x) :=
  w322627 (w203413 h h') le_rfl fun _ => w935483 _ _

lemma w250211 {J : Type} [Fintype J] {Θ : J → (v188849 T → ι → F) → w654877} (h : ∀ j, w851932 s (Θ j)) :
    w851932 (card J * s) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, w851932 (#S * s) fun x => ∏ j ∈ S, Θ j x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact w322627 (v708981.loc (w051011 (s := 0))) (by simp) fun _ => by simp
    | insert j S hj ih =>
      exact w322627 (w203413 (h j) ih) (by rw [card_insert_of_notMem hj]; linarith) fun _ => prod_insert hj
  exact key univ

lemma w795572 {J : Type} [Fintype J] {p : J → (v188849 T → ι → F) → Prop} (h : ∀ j, w851932 s fun x => v777704 (p j x)) :
    w851932 (card J * s) fun x => v777704 (∀ j, p j x) :=
  w322627 (w250211 h) le_rfl fun _ => w807731 _

lemma w923188 {p : (ι → F) → Prop} (h : w516496 s fun x => v777704 (p x)) :
    w851932 s fun x : v188849 T → ι → F => v777704 (∀ g, p (x g)) :=
  w322627 (v708981.loc h) le_rfl fun _ => w807731 _

lemma w404949 {p : (v188849 T × ι → F) → Prop} (h : w516496 s fun x => v777704 (p x)) :
    w851932 s fun x : v188849 T → ι → F => v777704 (∀ g, p fun q => x (g + q.1) q.2) :=
  w322627 (w599661 h) le_rfl fun _ => w807731 _

def w524328 (f : v188849 T → ℕ) (S : Finset (Fin T)) (g : v188849 T) : ℕ :=
  ∑ U ∈ S.powerset, f (g + ∑ i ∈ U, Pi.single i 1)

omit [Val] in
lemma w377862 (f : v188849 T → ℕ) (g : v188849 T) : w524328 f ∅ g = f g := by simp [w524328]

omit [Val] in
lemma w353752 (f : v188849 T → ℕ) {S : Finset (Fin T)} {i : Fin T} (hi : i ∉ S) (g : v188849 T) :
    w524328 f (insert i S) g = w524328 f S g + w524328 f S (g + Pi.single i 1) := by
  rw [w524328, sum_powerset_insert hi]
  refine congrArg _ (sum_congr rfl fun U hU => ?_)
  rw [sum_insert fun h => hi (mem_powerset.1 hU h), add_assoc]

omit [Val] in
lemma w821466 (f : v188849 T → ℕ) (g : v188849 T) : w524328 f univ g = ∑ g', f g' := by
  have val : ∀ (U : Finset (Fin T)) (k : Fin T), (∑ i ∈ U, Pi.single i 1 : v188849 T) k = if k ∈ U then 1 else 0 :=
    fun U k => by simp [Finset.sum_apply, Pi.single_apply]
  have inj : Function.Injective fun U : Finset (Fin T) => g + ∑ i ∈ U, Pi.single i 1 := fun U U' h => by
    ext k
    have := congrFun (add_left_cancel h) k
    rw [val, val] at this
    by_cases h1 : k ∈ U <;> by_cases h2 : k ∈ U' <;> simp_all
  rw [w524328, powerset_univ]
  exact ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by simp⟩).sum_comp f

lemma w135041 {w : ℕ} (S : Finset (Fin T)) : ∀ {ι : Type} [Nonempty ι] {a o : (ι → F) → Fin w → F},
    (∀ i, w843220 (a · i)) → (∀ i, w843220 (o · i)) → w851932 (#S * (7 * w + 1) + w) fun x : v188849 T → ι → F =>
      v777704 (∀ g, w733006 (o (x g)) = w524328 (fun g => w733006 (a (x g))) S g) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ a o ha ho
    refine w322627 (w923188 (w174327 ho ha)) (by simp) fun x => w279204 ?_
    simp only [w377862, w323031.eq_iff]
  | insert i S hi ih =>
    intro ι _ a o ha ho
    have add := w195602 w (ι := v188849 T × (ι ⊕ Fin w)) (a := fun x k => x (0, .inr k))
      (b := fun x k => x (Pi.single i 1, .inr k)) (c := fun x => o fun j => x (0, .inl j))
      (fun _ => w843220.v910903 _) (fun _ => w843220.v910903 _) (fun k => (ho k).w876644 fun j => ((0 : v188849 T), Sum.inl j)) (w843220.const 0)
    refine w322627 (w970593 (w997092 (ih (a := fun x => a fun j => x (.inl j)) (o := fun x k => x (.inr k))
      (fun k => (ha k).w876644 Sum.inl) fun _ => w843220.v910903 _) (w404949 add))
      (fun x g => w687516 w (w524328 (fun g => w733006 (a (x g))) S g)) fun x b => ?_) ?_ fun _ => rfl
    · simp only [Sum.elim_inl, Sum.elim_inr, add_zero, ZMod.val_zero, w353752 _ hi]
      refine ⟨fun h => ⟨funext fun g => w348184 (h.1 g), fun g => by rw [h.2, h.1, h.1]⟩, fun h => ?_⟩
      have hb : ∀ g, w733006 (b g) = w524328 (fun g => w733006 (a (x g))) S g := fun g => by
        have := w513146 (o (x g))
        rw [h.1]; exact w042790 (by rw [h.2] at this; omega)
      exact ⟨hb, fun g => by rw [h.2, ← hb, ← hb]⟩
    · rw [card_insert_of_notMem hi, Fintype.card_fin]; linarith

lemma w113267 [Nonempty ι] {w : ℕ} {a o : (ι → F) → Fin w → F} (ha : ∀ i, w843220 (a · i)) (ho : ∀ i, w843220 (o · i)) :
    w851932 (T * (7 * w + 1) + w) fun x : v188849 T → ι → F => v777704 (∀ g, w733006 (o (x g)) = ∑ g', w733006 (a (x g'))) :=
  w322627 (w135041 univ ha ho) (by simp) fun x => by simp only [w821466]

variable {C : Type} [Fintype C] {r v w : ℕ}

omit [Val] in
lemma w296707 (vr : C → Fin r) (n : C → ℕ) (j : Fin r) :
    ∑ k : {k // k ≤ j}, ∑ c : {c // vr c = k.1}, n c = ∑ c with vr c ≤ j, n c := by
  rw [← sum_fiberwise_of_maps_to (t := univ.filter (· ≤ j)) (g := vr) (by simp),
    sum_subtype (p := (· ≤ j)) _ (by simp)]
  refine sum_congr rfl fun k _ => (sum_subtype _ (fun c => ?_) _).symm
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ k.2, h⟩⟩

lemma w306449 [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, w843220 (y · c i)) (ho : ∀ k i, w843220 (o · k i)) : w516496 (1000 * (card C * (v + 1) + r * (w + 1))) fun x =>
      v777704 (∀ k, w733006 (o x k) = ∑ c : {c // vr c = k}, w733006 (y x c)) := by
  refine (w516496.w453232 fun k => w686888 (J := {c // vr c = k}) (fun c => hy c.1) (ho k)).mono (le_of_eq ?_)
    fun x => w781523 _
  have : ∑ k, card {c // vr c = k} = card C := by
    rw [← Fintype.card_sigma]; exact Fintype.card_congr (Equiv.sigmaFiberEquiv vr)
  simp only [add_assoc, ← mul_sum, sum_add_distrib, ← sum_mul, this]
  simp [mul_add]

lemma w659711 [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, w843220 (y · c i)) (ho : ∀ k i, w843220 (o · k i)) :
    w516496 (1000 * (card C * (v + 1) + r * (r + 3) * (w + 1))) fun x =>
      v777704 (∀ j, w733006 (o x j) = ∑ c with vr c ≤ j, w733006 (y x c)) := by
  have tree := fun j : Fin r => w550935 (s' := 1000 * (r * (w + 1) + w + 1))
    (w686888 (ι := ι ⊕ Fin r × Fin w) (J := {k // k ≤ j}) (a := fun x k i => x (.inr (k.1, i)))
      (fun _ _ => w843220.v910903 _) fun i => (ho j i).w876644 Sum.inl) (by
        gcongr; exact (Fintype.card_subtype_le _).trans (by simp))
  refine w550935 (w243959 (w782360 (w306449 vr (ι := ι ⊕ Fin r × Fin w) (o := fun x k i => x (.inr (k, i)))
    (fun c i => (hy c i).w876644 Sum.inl) fun _ _ => w843220.v910903 _) (w624417 tree))
    (fun x p => w687516 w (∑ c : {c // vr c = p.1}, w733006 (y x c)) p.2) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, ← w296707]
    refine ⟨fun h => ⟨funext fun p => congrFun (w348184 (h.1 p.1)) p.2, fun j => by simp only [h.2, h.1]⟩,
      fun h => ?_⟩
    have hb : ∀ k, w733006 (fun i => b (k, i)) = ∑ c : {c // vr c = k}, w733006 (y x c) := fun k => by
      rw [h.1]
      refine w042790 (k := ∑ c : {c // vr c = k}, w733006 (y x c)) (lt_of_le_of_lt ?_ (w513146 (o x k)))
      rw [h.2]
      exact single_le_sum (f := fun k' : {k' // k' ≤ k} => ∑ c : {c // vr c = k'.1}, w733006 (y x c))
        (fun _ _ => Nat.zero_le _) (mem_univ ⟨k, le_rfl⟩)
    exact ⟨hb, fun j => by simp only [h.2, hb]⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w)]

lemma w410582 [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, w843220 (y · c i)) (ho : ∀ k i, w843220 (o · k i)) :
    w851932 (1000 * (card C * (v + 1) + r * (T + r + 4) * (w + 1))) fun x : v188849 T → ι → F =>
      v777704 (∀ j g, w733006 (o (x g) j) = ∑ g', ∑ c with vr c ≤ j, w733006 (y (x g') c)) := by
  refine w322627 (w970593 (w997092
    (w923188 (w659711 vr (ι := ι ⊕ Fin r × Fin w) (o := fun x k i => x (.inr (k, i)))
      (fun c i => (hy c i).w876644 Sum.inl) fun _ _ => w843220.v910903 _))
    (w795572 fun j : Fin r => w113267 (ι := ι ⊕ Fin r × Fin w) (a := fun x i => x (.inr (j, i)))
      (fun _ => w843220.v910903 _) fun i => (ho j i).w876644 Sum.inl))
    (fun x g p => w687516 w (∑ c with vr c ≤ p.1, w733006 (y (x g) c)) p.2) fun x b => ?_) ?_ fun _ => rfl
  · simp only [Sum.elim_inl, Sum.elim_inr]
    refine ⟨fun h => ⟨funext₂ fun g p => congrFun (w348184 (h.1 g p.1)) p.2, fun j g => by simp only [h.2, h.1]⟩,
      fun h => ?_⟩
    have hb : ∀ g j, w733006 (fun i => b g (j, i)) = ∑ c with vr c ≤ j, w733006 (y (x g) c) := fun g j => by
      rw [h.1]
      refine w042790 (k := ∑ c with vr c ≤ j, w733006 (y (x g) c)) (lt_of_le_of_lt ?_ (w513146 (o (x g) j)))
      rw [h.2]
      exact single_le_sum (f := fun g' => ∑ c with vr c ≤ j, w733006 (y (x g') c)) (fun _ _ => Nat.zero_le _)
        (mem_univ g)
    exact ⟨hb, fun j g => by simp only [h.2, hb]⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w), Nat.zero_le (r * T), Nat.zero_le (r * T * w)]

end
end w357961.v810778.w830823
