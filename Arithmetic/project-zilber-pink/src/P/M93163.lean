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
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : w851932 (card B + s) fun x => v777704 (q x) := by
  exact w322627 (w256543 h) le_rfl fun x => (w285766.w963056 (f x) (e x)).symm

lemma w997092 {p q : (v188849 T → ι → F) → Prop} (h : w851932 s fun x => v777704 (p x)) (h' : w851932 s' fun x => v777704 (q x)) :
    w851932 (s + s') fun x => v777704 (p x ∧ q x) := by
  exact w322627 (w203413 h h') le_rfl fun x => w935483 _ _

lemma w250211 {J : Type} [Fintype J] {Θ : J → (v188849 T → ι → F) → w654877} (h : ∀ j, w851932 s (Θ j)) :
    w851932 (card J * s) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, w851932 (#S * s) fun x => ∏ j ∈ S, Θ j x := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact w322627 (v708981.loc (w051011 (ι := ι) (s := 0))) (by simp) fun x => by simp
    | insert j S hj ih =>
      exact w322627 (w203413 (h j) ih) (by rw [card_insert_of_notMem hj]; nlinarith)
        fun x => prod_insert hj
  simpa using key univ

lemma w795572 {J : Type} [Fintype J] {p : J → (v188849 T → ι → F) → Prop} (h : ∀ j, w851932 s fun x => v777704 (p j x)) :
    w851932 (card J * s) fun x => v777704 (∀ j, p j x) := by
  exact w322627 (w250211 h) le_rfl fun x => w807731 _

lemma w923188 {p : (ι → F) → Prop} (h : w516496 s fun x => v777704 (p x)) :
    w851932 s fun x : v188849 T → ι → F => v777704 (∀ g, p (x g)) := by
  exact w322627 (v708981.loc h) le_rfl fun x => w807731 _

lemma w404949 {p : (v188849 T × ι → F) → Prop} (h : w516496 s fun x => v777704 (p x)) :
    w851932 s fun x : v188849 T → ι → F => v777704 (∀ g, p fun q => x (g + q.1) q.2) := by
  exact w322627 (w599661 h) le_rfl fun x => w807731 _

def w524328 (f : v188849 T → ℕ) (S : Finset (Fin T)) (g : v188849 T) : ℕ :=
  ∑ U ∈ S.powerset, f (g + ∑ i ∈ U, Pi.single i 1)

omit [Val] in
lemma w377862 (f : v188849 T → ℕ) (g : v188849 T) : w524328 f ∅ g = f g := by
  simp [w524328]

omit [Val] in
lemma w353752 (f : v188849 T → ℕ) {S : Finset (Fin T)} {i : Fin T} (hi : i ∉ S) (g : v188849 T) :
    w524328 f (insert i S) g = w524328 f S g + w524328 f S (g + Pi.single i 1) := by
  unfold w524328
  rw [sum_powerset_insert hi]
  congr 1
  refine sum_congr rfl fun U hU => ?_
  have : i ∉ U := fun h => hi (mem_powerset.1 hU h)
  rw [sum_insert this, add_assoc]

omit [Val] in
lemma w821466 (f : v188849 T → ℕ) (g : v188849 T) : w524328 f univ g = ∑ g', f g' := by
  unfold w524328
  rw [powerset_univ]
  have hinj : Function.Injective fun U : Finset (Fin T) => g + ∑ i ∈ U, (Pi.single i 1 : v188849 T) := by
    intro U U' hU
    have h2 := add_left_cancel hU
    ext j
    have := congrFun h2 j
    simp only [Finset.sum_apply, Pi.single_apply, sum_ite_eq', eq_comm (a := j)] at this
    by_cases a : j ∈ U <;> by_cases b : j ∈ U' <;> simp_all
  have hbij : Function.Bijective fun U : Finset (Fin T) => g + ∑ i ∈ U, (Pi.single i 1 : v188849 T) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩
  exact Fintype.sum_bijective _ hbij _ _ fun _ => rfl

lemma w135041 {w : ℕ} (S : Finset (Fin T)) : ∀ {ι : Type} [Nonempty ι] {a o : (ι → F) → Fin w → F},
    (∀ i, w843220 (a · i)) → (∀ i, w843220 (o · i)) → w851932 (#S * (7 * w + 1) + w) fun x : v188849 T → ι → F =>
      v777704 (∀ g, w733006 (o (x g)) = w524328 (fun g => w733006 (a (x g))) S g) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ a o ha ho
    refine w322627 (w923188 (w174327 ho ha)) (by simp) fun x => w279204 ?_
    simp only [w377862]
    exact forall_congr' fun g => w323031.eq_iff
  | insert i S hi ih =>
    intro ι _ a o ha ho
    have h1 := ih (ι := ι ⊕ Fin w) (a := fun y => a fun j => y (.inl j)) (o := fun y k => y (.inr k))
      (fun k => (ha k).w876644 _) (fun k => w843220.v910903 _)
    have h2 := w404949 (T := T) (w195602 w (ι := v188849 T × (ι ⊕ Fin w))
      (a := fun y k => y (0, .inr k)) (b := fun y k => y (Pi.single i 1, .inr k))
      (c := fun y k => o (fun j => y (0, .inl j)) k) (ci := fun _ => 0)
      (fun k => w843220.v910903 _) (fun k => w843220.v910903 _) (fun k => (ho k).w876644 _) (w843220.const 0))
    refine w322627 (w970593 (q := fun x => ∀ g, w733006 (o (x g)) = w524328 (fun g => w733006 (a (x g))) (insert i S) g)
      (w997092 h1 h2) (fun x g => w687516 w (w524328 (fun g => w733006 (a (x g))) S g)) ?_)
      (by rw [card_insert_of_notMem hi, Fintype.card_fin]; ring_nf; omega) fun _ => rfl
    intro x b
    simp only [Sum.elim_inl, Sum.elim_inr, add_zero, ZMod.val_zero]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨funext fun g => w348184 (h1 g), fun g => ?_⟩
      rw [h2 g, w353752 _ hi, h1, h1]
    · rintro ⟨rfl, hq⟩
      have hlt : ∀ g, w524328 (fun g => w733006 (a (x g))) S g < 2 ^ w := fun g => by
        have h3 := hq g
        rw [w353752 _ hi] at h3
        have := w513146 (o (x g))
        omega
      refine ⟨fun g => w042790 (hlt g), fun g => ?_⟩
      rw [w042790 (hlt _), w042790 (hlt _), ← w353752 _ hi, hq]

lemma w113267 [Nonempty ι] {w : ℕ} {a o : (ι → F) → Fin w → F} (ha : ∀ i, w843220 (a · i)) (ho : ∀ i, w843220 (o · i)) :
    w851932 (T * (7 * w + 1) + w) fun x : v188849 T → ι → F => v777704 (∀ g, w733006 (o (x g)) = ∑ g', w733006 (a (x g'))) := by
  exact w322627 (w135041 univ ha ho) (by simp) fun x => w279204 (forall_congr' fun g => by rw [w821466])

variable {C : Type} [Fintype C] {r v w : ℕ}

omit [Val] in
lemma w296707 (vr : C → Fin r) (n : C → ℕ) (j : Fin r) :
    ∑ k : {k // k ≤ j}, ∑ c : {c // vr c = k.1}, n c = ∑ c with vr c ≤ j, n c := by
  rw [← sum_fiberwise_of_maps_to (s := {c | vr c ≤ j}) (t := {k | k ≤ j}) (g := vr) (by simp)]
  rw [sum_subtype ({k | k ≤ j} : Finset (Fin r)) (p := fun k => k ≤ j) (by simp)]
  refine sum_congr rfl fun k _ => (sum_subtype _ (fun c => ?_) n).symm
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ k.2, h⟩⟩

lemma w306449 [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, w843220 (y · c i)) (ho : ∀ k i, w843220 (o · k i)) : w516496 (1000 * (card C * (v + 1) + r * (w + 1))) fun x =>
      v777704 (∀ k, w733006 (o x k) = ∑ c : {c // vr c = k}, w733006 (y x c)) := by
  have hk : ∀ k : Fin r, w516496 (1000 * (card {c // vr c = k} * (v + 1) + w + 1))
      fun x => v777704 (w733006 (o x k) = ∑ c : {c // vr c = k}, w733006 (y x c)) := fun k =>
    w686888 (J := {c // vr c = k}) (a := fun x c => y x c.1) (o := fun x => o x k) (fun c i => hy c i)
      (fun i => ho k i)
  have hC : ∑ k : Fin r, card {c // vr c = k} = card C := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv vr)]
  refine w516496.mono (w516496.w453232 hk) ?_ fun x => (w807731 _).symm
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul, hC]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring_nf; omega

lemma w659711 [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, w843220 (y · c i)) (ho : ∀ k i, w843220 (o · k i)) :
    w516496 (1000 * (card C * (v + 1) + r * (r + 3) * (w + 1))) fun x =>
      v777704 (∀ j, w733006 (o x j) = ∑ c with vr c ≤ j, w733006 (y x c)) := by
  have hf := w306449 vr (ι := ι ⊕ (Fin r × Fin w)) (v := v) (w := w)
    (y := fun (x : ι ⊕ (Fin r × Fin w) → F) c i => y (fun j => x (.inl j)) c i)
    (o := fun (x : ι ⊕ (Fin r × Fin w) → F) (k : Fin r) (i : Fin w) => x (.inr (k, i))) (fun c i => (hy c i).w876644 _) (fun k i => w843220.v910903 _)
  have ht : ∀ j : Fin r, w516496 (1000 * (r * (w + 1) + w + 1)) fun x : ι ⊕ (Fin r × Fin w) → F =>
      v777704 (w733006 (fun i => o (fun l => x (.inl l)) j i) = ∑ k : {k // k ≤ j}, w733006 fun i => x (.inr (k.1, i))) := fun j =>
    w550935 (w686888 (ι := ι ⊕ (Fin r × Fin w)) (J := {k // k ≤ j}) (v := w) (w := w)
      (a := fun (x : ι ⊕ (Fin r × Fin w) → F) (k : {k // k ≤ j}) (i : Fin w) => x (.inr (k.1, i)))
      (o := fun (x : ι ⊕ (Fin r × Fin w) → F) i => o (fun l => x (.inl l)) j i) (fun k i => w843220.v910903 _) (fun i => (ho j i).w876644 _))
      (by have := Fintype.card_subtype_le (fun k : Fin r => k ≤ j); simp only [Fintype.card_fin] at this; nlinarith)
  refine w550935 (w243959 (q := fun x => ∀ j, w733006 (o x j) = ∑ c with vr c ≤ j, w733006 (y x c)) (w782360 hf (w624417 ht))
    (fun x p => w687516 w (∑ c : {c // vr c = p.1}, w733006 (y x c)) p.2) ?_) (by simp only [Fintype.card_prod, Fintype.card_fin]; ring_nf; omega)
  intro x b
  simp only [Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨funext fun p => congrFun (w348184 (h1 p.1)) p.2, fun j => ?_⟩
    rw [h2 j, ← w296707 vr (fun c => w733006 (y x c)) j]
    exact sum_congr rfl fun k _ => h1 k.1
  · rintro ⟨rfl, hq⟩
    have hlt : ∀ k, ∑ c : {c // vr c = k}, w733006 (y x c) < 2 ^ w := fun k => by
      have h3 : ∑ c : {c // vr c = k}, w733006 (y x c) ≤ ∑ c with vr c ≤ k, w733006 (y x c) := by
        rw [← w296707 vr (fun c => w733006 (y x c)) k]
        exact single_le_sum (f := fun k' : {k' // k' ≤ k} => ∑ c : {c // vr c = k'.1}, w733006 (y x c))
          (fun _ _ => Nat.zero_le _) (mem_univ ⟨k, le_rfl⟩)
      have := w513146 (o x k)
      rw [hq k] at this
      omega
    refine ⟨fun k => w042790 (hlt k), fun j => ?_⟩
    rw [hq j, ← w296707 vr (fun c => w733006 (y x c)) j]
    exact sum_congr rfl fun k _ => (w042790 (hlt k.1)).symm

lemma w410582 [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, w843220 (y · c i)) (ho : ∀ k i, w843220 (o · k i)) :
    w851932 (1000 * (card C * (v + 1) + r * (T + r + 4) * (w + 1))) fun x : v188849 T → ι → F =>
      v777704 (∀ j g, w733006 (o (x g) j) = ∑ g', ∑ c with vr c ≤ j, w733006 (y (x g') c)) := by
  have hl := w923188 (T := T) (w659711 vr (ι := ι ⊕ (Fin r × Fin w))
    (v := v) (w := w) (y := fun (x : ι ⊕ (Fin r × Fin w) → F) c i => y (fun j => x (.inl j)) c i)
    (o := fun (x : ι ⊕ (Fin r × Fin w) → F) (j : Fin r) (i : Fin w) => x (.inr (j, i)))
    (fun c i => (hy c i).w876644 _) (fun k i => w843220.v910903 _))
  have ht := w795572 (T := T) fun j : Fin r => w113267 (ι := ι ⊕ (Fin r × Fin w)) (T := T) (w := w)
    (a := fun (x : ι ⊕ (Fin r × Fin w) → F) (i : Fin w) => x (.inr (j, i)))
    (o := fun (x : ι ⊕ (Fin r × Fin w) → F) (i : Fin w) => o (fun k => x (.inl k)) j i) (fun i => w843220.v910903 _)
    (fun i => (ho j i).w876644 _)
  refine w322627 (w970593 (q := fun x => ∀ j g, w733006 (o (x g) j) = ∑ g', ∑ c with vr c ≤ j, w733006 (y (x g') c))
    (w997092 hl ht) (fun x g p => w687516 w (∑ c with vr c ≤ p.1, w733006 (y (x g) c)) p.2) ?_)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; ring_nf; omega) fun _ => rfl
  intro x b
  simp only [Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨funext fun g => funext fun p => congrFun (w348184 (h1 g p.1)) p.2, fun j g => ?_⟩
    rw [h2 j g]
    exact sum_congr rfl fun g' _ => h1 g' j
  · rintro ⟨rfl, hq⟩
    have hlt : ∀ g j, ∑ c with vr c ≤ j, w733006 (y (x g) c) < 2 ^ w := fun g j => by
      have h3 := single_le_sum (f := fun g' => ∑ c with vr c ≤ j, w733006 (y (x g') c))
        (fun _ _ => Nat.zero_le _) (mem_univ g)
      have := w513146 (o (x g) j)
      rw [hq j g] at this
      omega
    refine ⟨fun g j => w042790 (hlt g j), fun j g => ?_⟩
    rw [hq j g]
    exact sum_congr rfl fun g' _ => (w042790 (hlt g' j)).symm

end
end w357961.v810778.w830823
