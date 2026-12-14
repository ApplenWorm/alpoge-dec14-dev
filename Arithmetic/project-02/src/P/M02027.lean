import P.M88488

noncomputable section

namespace w439130.w824234

open MvPolynomial V.w052580 Encodable w525255

namespace w955207

variable {α β : Type} [Primcodable α] [Primcodable β] (D : w717639)
include D

theorem w653043 {φ ψ : α → (ℕ → ℂ) → ℂ} {op : ℂ → ℂ → ℂ} {Q : (ℕ → ℂ) → Prop}
    (hQ : v750849 fun (_ : α) z => Q z) (w643549 : ∀ z : ℕ → ℂ, Q z ↔ z 0 = op (z 3) (z 1))
    (hφ : v425721 φ) (hψ : v425721 ψ) : v425721 fun a x => op (φ a x) (ψ a x) := by
  refine w757615 D (w525280 D hφ hψ) (l := fun _ => [true, false]) (Computable.const _) hQ fun a x => ?_
  simp only [w643549, w799422, w670021, w231015]
  exact (w367020 (G := fun u v => x 0 = op u v)).symm

theorem w712498 {φ : α → (ℕ → ℂ) → ℂ} {op : α → ℂ → ℂ} {Q : α → (ℕ → ℂ) → Prop} (hQ : v750849 Q)
    (w643549 : ∀ a z, Q a z ↔ z 0 = op a (z 1)) (hφ : v425721 φ) : v425721 fun a x => op a (φ a x) := by
  refine w757615 D (w721999 D hφ) (l := fun _ => [()]) (Computable.const _) hQ fun a x => ?_
  simp only [w643549, w799422, w231015]
  exact (w992329 (G := fun u => x 0 = op a u)).symm

theorem w850486 (w686387 : w173926) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : v425721 φ) (hψ : v425721 ψ) :
    v425721 fun a x => φ a x + ψ a x :=
  w653043 D (op := (· + ·)) (w409246 D w686387 (X 0 - (X 3 + X 1))) (fun z => by simp [sub_eq_zero]) hφ hψ

theorem w990796 (w686387 : w173926) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : v425721 φ) (hψ : v425721 ψ) :
    v425721 fun a x => φ a x - ψ a x :=
  w653043 D (op := (· - ·)) (w409246 D w686387 (X 0 - (X 3 - X 1))) (fun z => by simp [sub_eq_zero]) hφ hψ

theorem w031934 (w686387 : w173926) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : v425721 φ) (hψ : v425721 ψ) :
    v425721 fun a x => φ a x * ψ a x :=
  w653043 D (op := (· * ·)) (w409246 D w686387 (X 0 - X 3 * X 1)) (fun z => by simp [sub_eq_zero]) hφ hψ

theorem w561677 (w686387 : w173926) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : v425721 φ) (hψ : v425721 ψ) :
    v425721 fun a x => φ a x / ψ a x := by
  have hQ : v750849 fun (_ : α) (z : ℕ → ℂ) => (z 1 = 0 ∧ z 0 = 0) ∨ (¬ z 1 = 0 ∧ z 0 * z 1 = z 3) :=
    w650567 (D.or (D.and (w409246 D w686387 (X 1)) (w409246 D w686387 (X 0)))
      (D.and (w693357 D w686387 (X 1)) (w409246 D w686387 (X 0 * X 1 - X 3)))) fun _ z => by
        simp [sub_eq_zero]
  refine w653043 D (op := (· / ·)) hQ (fun z => ?_) hφ hψ
  by_cases h : z 1 = 0
  · simp [h]
  · simp [h, eq_div_iff h]

theorem w413169 (w473844 : w323431) {f : α → ℕ} (hf : Computable f) : v425721 fun a x => x (f a) :=
  w650567 (D.zero (w473844.sub (w473844.var (f := fun _ : α => 0) (Computable.const 0))
    (w473844.var (f := fun a => f a + 1) (by fun_prop)))).1 fun a x => by simp [sub_eq_zero]

theorem w163274 (w473844 : w323431) {f : α → ℤ} (hf : Computable f) : v425721 fun a (_ : ℕ → ℂ) => (f a : ℂ) :=
  w650567 (D.zero (w473844.sub (w473844.var (f := fun _ : α => 0) (Computable.const 0)) (w473844.int hf))).1
    fun a x => by simp [sub_eq_zero]

theorem w491350 (w473844 : w323431) {φ : α → (ℕ → ℂ) → ℂ} {n : α → ℕ} (hφ : v425721 φ) (hn : Computable n) :
    v425721 fun a x => φ a x ^ n a := by
  have hP : w557926 fun a => (X 0 - ∏ _i ∈ Finset.range (n a), X 1 : MvPolynomial ℕ ℤ) :=
    w473844.sub (w473844.var (f := fun _ : α => 0) (Computable.const 0))
      (w473844.prod (p := fun _ : α × ℕ => (X 1 : MvPolynomial ℕ ℤ)) hn
        (w473844.var (f := fun _ : α × ℕ => 1) (Computable.const 1)))
  exact w712498 D (op := fun a u => u ^ n a) (D.zero hP).1 (fun a z => by simp [sub_eq_zero]) hφ

theorem w092556 (w473844 : w323431) {c : α → v107705} {φ : α × ℕ → (ℕ → ℂ) → ℂ} (hc : Computable c) (hφ : v425721 φ) :
    v425721 fun a x => (c a).val fun i => φ (a, i) x := by
  have h0 : w557926 fun a => (c a).val (X : ℕ → MvPolynomial ℕ ℤ) := ⟨c, hc, fun _ => rfl⟩
  have h1 : w557926 fun q : α × ℕ => (X (2 * q.2 + 1) : MvPolynomial ℕ ℤ) := w473844.var (by fun_prop)
  have hP := w473844.sub (w473844.var (f := fun _ : α => 0) (Computable.const 0)) (w473844.subst h0 h1)
  refine w757615 D hφ (l := fun a => List.range (bound (c a))) (w823596.w686899.v377363 (w931091 hc))
    (D.zero hP).1 fun a x => ?_
  simp only [map_sub, aeval_X, w062913, w799422, w329752, w890333, List.mem_range, sub_eq_zero]
  constructor
  · intro h
    exact ⟨fun i => φ (a, i) fun i => x (i + 1), fun i _ => rfl, h⟩
  · rintro ⟨y, hy, h⟩
    rw [h]
    exact w282254 _ fun m hm i hi => hy i (w278937 _ m hm i hi)

theorem w578865 {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} (hφ : v425721 φ) (hl : Computable l) :
    v425721 fun a x => ((l a).map fun b => φ (a, b) x).sum := by
  refine w757615 D hφ hl (w640109 D (P := fun a => w883245 ((l a).map encode)) (w924055 hl))
    fun a x => ?_
  simp only [w041489, List.map_map, Function.comp_def, w799422, w329752, sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun k => (decode (α := β) k).elim 0 fun b => φ (a, b) fun i => x (i + 1), fun b _ => by simp [encodek], ?_⟩
    rw [h]
    congr 1
    exact List.map_congr_left fun b _ => by simp [encodek]
  · rintro ⟨y, hy, h⟩
    rw [h]
    congr 1
    exact List.map_congr_left hy

theorem w987991 {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} (hφ : v425721 φ) (hl : Computable l) :
    v425721 fun a x => ((l a).map fun b => φ (a, b) x).prod := by
  refine w757615 D hφ hl (w640109 D (P := fun a => w566154 ((l a).map encode)) (w731319 hl))
    fun a x => ?_
  simp only [w704502, List.map_map, Function.comp_def, w799422, w329752, sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun k => (decode (α := β) k).elim 0 fun b => φ (a, b) fun i => x (i + 1), fun b _ => by simp [encodek], ?_⟩
    rw [h]
    congr 1
    exact List.map_congr_left fun b _ => by simp [encodek]
  · rintro ⟨y, hy, h⟩
    rw [h]
    congr 1
    exact List.map_congr_left hy

theorem w834392 (w473844 : w323431) {n : α → ℕ} {φ : α × ℕ × ℕ → (ℕ → ℂ) → ℂ} (hn : Computable n) (hφ : v425721 φ) :
    v425721 fun a x => (Matrix.of fun i j : Fin (n a) => φ (a, i, j) x).det := by
  have hP : w557926 fun a => (X 0 - (Matrix.of fun i j : Fin (n a) =>
      (X (2 * encode ((i : ℕ), (j : ℕ)) + 1) : MvPolynomial ℕ ℤ)).det) :=
    w473844.sub (w473844.var (f := fun _ : α => 0) (Computable.const 0))
      (w473844.det hn (w473844.var (f := fun q : α × ℕ × ℕ => 2 * encode (q.2.1, q.2.2) + 1) (by fun_prop)))
  refine w757615 D hφ (l := fun a => w140197 (n a)) (w328617 hn) (D.zero hP).1 fun a x => ?_
  simp only [map_sub, aeval_X, eval_det, w799422, w329752, sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun k => (decode (α := ℕ × ℕ) k).elim 0 fun q => φ (a, q) fun i => x (i + 1),
      fun q _ => by dsimp only; rw [encodek]; rfl, ?_⟩
    rw [h]
    congr 1
    ext i j
    simp only [Matrix.of_apply, encodek]
    rfl
  · rintro ⟨y, hy, h⟩
    rw [h]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    exact hy _ (w420307 i.2 j.2)

theorem w237019 {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β} {φ : α × β → (ℕ → ℂ) → ℂ}
    (he : w026761 e) (hφ : v425721 φ) :
    (v425721 fun a x => ∑ i, φ (a, e a i) x) ∧ v425721 fun a x => ∏ i, φ (a, e a i) x := by
  obtain ⟨L, hL, w649543⟩ := he
  refine ⟨w087431 (w578865 D hφ hL) fun a x => ?_, w087431 (w987991 D hφ hL) fun a x => ?_⟩
  · rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_coe, ← Multiset.map_coe, w649543, Multiset.map_map]
    rfl
  · rw [Finset.prod_eq_multiset_prod, ← Multiset.prod_coe, ← Multiset.map_coe, w649543, Multiset.map_map]
    rfl

theorem w760192 {φ : α → (ℕ → ℂ) → ℂ} {ψ : α × ℕ → (ℕ → ℂ) → ℂ} (hφ : v425721 φ) (hψ : v425721 ψ) :
    v425721 fun (p : α × ℕ) x => v189870 (φ p.1 x) (fun i => ψ (p.1, i) x) p.2 := by
  refine w087431 (w399643 D (b := fun p : α × ℕ => p.2 = 0) (w823596.w686899.w432057 Computable.snd (Computable.const 0))
    (w481012 D (f := (Prod.fst : α × ℕ → α)) (v := Prod.snd) hφ Computable.fst Computable.snd)
    (w481012 D (f := fun p : α × ℕ => (p.1, p.2 - 1)) (v := Prod.snd) hψ (by fun_prop) Computable.snd))
    fun p x => ?_
  obtain ⟨a, _ | k⟩ := p <;> rfl

theorem w776194 (w473844 : w323431) {T : α → List ℕ} {ψ : α × ℕ → (ℕ → ℂ) → ℂ} (hT : Computable T) (hψ : v425721 ψ) :
    v425721 fun (p : α × ℕ) x => v918387 (T p.1) (fun i => ψ (p.1, i) x) p.2 := by
  have hg : Computable fun p : α × ℕ => (p.1, (T p.1).getD p.2 0) :=
    Computable.fst.pair (w823596.w686899.v456483 (hT.comp Computable.fst) Computable.snd (Computable.const 0))
  refine w087431 (w399643 D (b := fun p : α × ℕ => p.2 < (T p.1).length)
    (w823596.w686899.w919419 Computable.snd (w823596.w686899.v563674 (hT.comp Computable.fst)))
    (w481012 D (f := fun p : α × ℕ => (p.1, (T p.1).getD p.2 0)) (v := Prod.snd) hψ hg Computable.snd)
    (w163274 D w473844 (f := fun _ : α × ℕ => (0 : ℤ)) (Computable.const 0))) fun p x => ?_
  simp only [w824234.v918387, w927777]
  split_ifs <;> simp

end w955207

end w439130.w824234
