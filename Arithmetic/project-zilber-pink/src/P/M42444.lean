import P.M77761
set_option autoImplicit false
noncomputable section
namespace w581521.w476069.v011509
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R] {Λ : v574918 l} {A : Subring R} {Ψ w306442 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : w427199 n R}

variable (H Λ) in
def w682062 (ν : Fin l → ℤ) : Prop := ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i ⬝ᵥ ν ≠ 0
theorem w682062.v480196 (h : w682062 H Λ ν) : w682062 H Λ (-ν) := fun i a b => by rw [dotProduct_neg]; exact neg_ne_zero.2 (h i a b)
theorem w414510 {v : Fin l → ℤ} (h : 0 ≤ v) (h0 : v ≠ 0) : 0 < v ⬝ᵥ 1 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h0
  exact Finset.sum_pos' (fun k _ => by simpa using h k) ⟨k, Finset.mem_univ _, by simpa using lt_of_le_of_ne (h k) (Ne.symm hk)⟩
theorem w546576 (σ : Std H) : w682062 H Λ 1 := fun i a _ => (σ.base.2 i).elim (fun h => (w414510 h a).ne') fun h e => by
  have := w414510 (neg_nonneg.2 h) (neg_ne_zero.2 a)
  rw [neg_dotProduct, e] at this; omega
variable (H Λ) in
structure v393366 (i : Fin n) (ν w366876 ν' : Fin l → ℤ) : Prop where
  mem : H.wt i ∈ Λ
  pos : 0 < H.wt i ⬝ᵥ ν
  zero : H.wt i ⬝ᵥ w366876 = 0
  neg : H.wt i ⬝ᵥ ν' < 0
  w000418 : ∀ a, a ≠ i → H.wt a ∈ Λ → 0 < H.wt a ⬝ᵥ ν → 0 < H.wt a ⬝ᵥ w366876 ∧ 0 < H.wt a ⬝ᵥ ν'
theorem v791119 (σ : Std H) (hν : w682062 H Λ ν) (h : ∃ i, H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0) :
    ∃ i w366876 ν', H.wt i ⬝ᵥ μ < 0 ∧ v393366 H Λ i ν w366876 ν' := by
  obtain ⟨i, hi, w544947⟩ := Set.exists_min_image {i | H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0} (fun i => H.wt i ⬝ᵥ ν) (Set.toFinite _) h
  obtain ⟨h1, h2, h3⟩ := hi
  obtain ⟨j, e⟩ := w224517 σ i
  obtain ⟨_, ρ, c⟩ := σ.w255345 (w261365 h2.ne') e
  refine ⟨i, (2 : ℤ) • ν - (H.wt i ⬝ᵥ ν) • ρ, (4 : ℤ) • ν - (2 * (H.wt i ⬝ᵥ ν) + 1) • ρ, h3, h1, h2, ?_, ?_, fun a a1 a2 a3 => ?_⟩ <;>
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  · rw [c.two]; omega
  · rw [c.two]; omega
  have w583709 := (c.w236842 a).2
  by_cases k : 0 < H.wt a ⬝ᵥ ρ
  · obtain ⟨b, hb⟩ := v105279 c k
    have e1 := H.w779923 _ _ _ hb
    have w277002 : H.wt b ≠ 0 := fun z => a1 (H.one _ _ (by rw [e1, z, add_zero]) (w261365 a3.ne'))
    have w747348 : H.wt b ∈ Λ := by simpa [e1] using sub_mem a2 h1
    obtain ⟨b', e'⟩ := w224517 σ b
    have e2 : ∀ s, H.wt a ⬝ᵥ s = H.wt i ⬝ᵥ s + H.wt b ⬝ᵥ s := fun s => by rw [e1, add_dotProduct]
    have w087246 := hν b w277002 w747348
    have w105579 := e2 ν
    have w358612 := e2 μ
    have w862949 := w964868 e' ν
    have w343697 := w964868 e' μ
    have w330112 : 0 < H.wt b ⬝ᵥ ν := by
      by_contra f
      by_cases f' : H.wt a ⬝ᵥ μ < 0
      · have : H.wt i ⬝ᵥ ν ≤ H.wt a ⬝ᵥ ν := w544947 a ⟨a2, a3, f'⟩
        omega
      · have : H.wt i ⬝ᵥ ν ≤ H.wt b' ⬝ᵥ ν := w544947 b' ⟨w532924 e' w747348, by omega, by omega⟩
        omega
    have := mul_nonneg h2.le (sub_nonneg.2 w583709)
    constructor <;> nlinarith
  · have := mul_nonneg h2.le (neg_nonneg.2 (not_lt.1 k))
    constructor <;> nlinarith
theorem v393366.v156897 {w366876 ν'} (d : v393366 H Λ i ν w366876 ν') (σ : Std H) (hν : w682062 H Λ ν) {a} (h : H.wt a ∈ Λ) (p : 0 < H.wt a ⬝ᵥ w366876) :
    a ≠ i ∧ 0 < H.wt a ⬝ᵥ ν := by
  obtain ⟨b, e⟩ := w224517 σ a
  have q0 := hν a (w261365 p.ne') h
  have w087246 := w964868 e w366876
  have w105579 := d.w000418 b (fun f => by rw [f, d.zero] at w087246; omega) (w532924 e h)
  rw [w964868 e, w087246] at w105579
  exact ⟨fun f => by rw [f, d.zero] at p; omega, by omega⟩
theorem w623741 (σ : Std H) (hμ : w682062 H Λ μ) {P : (Fin l → ℤ) → Prop}
    (st : ∀ i ν w366876 ν', w682062 H Λ ν → w682062 H Λ ν' → H.wt i ⬝ᵥ μ < 0 → v393366 H Λ i ν w366876 ν' → P ν' → P ν)
    (b : ∀ ν, (∀ i, H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ν → 0 < H.wt i ⬝ᵥ μ) → P ν) (hν : w682062 H Λ ν) : P ν := by
  obtain ⟨N, hN⟩ : ∃ N, {i | H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0}.ncard < N := ⟨_, Nat.lt_succ_self _⟩
  induction N generalizing ν with
  | zero => omega
  | succ N ih =>
    by_cases h : ∃ i, H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν ∧ H.wt i ⬝ᵥ μ < 0
    · obtain ⟨i, w366876, ν', h3, d⟩ := v791119 σ hν h
      have w456038 : ∀ a, H.wt a ∈ Λ → 0 < H.wt a ⬝ᵥ ν → H.wt a ⬝ᵥ ν' ≠ 0 ∧ (H.wt a ⬝ᵥ ν' < 0 → H.wt a ⬝ᵥ μ < 0) := fun a b c => by
        by_cases f : a = i
        · rw [f]; exact ⟨d.neg.ne, fun _ => h3⟩
        · have := d.w000418 a f b c; omega
      have w475049 : ∀ a, H.wt a ≠ 0 → H.wt a ∈ Λ → H.wt a ⬝ᵥ ν' ≠ 0 ∧ (0 < H.wt a ⬝ᵥ ν' → H.wt a ⬝ᵥ μ < 0 → 0 < H.wt a ⬝ᵥ ν) := fun a b c => by
        obtain ⟨a', e'⟩ := w224517 σ a
        have q0 := hν a b c
        have w087246 := w456038 a c
        have w105579 := w456038 a' (w532924 e' c)
        rw [w964868 e', w964868 e', w964868 e'] at w105579
        omega
      have r : w682062 H Λ ν' := fun a b c => (w475049 a b c).1
      refine st i ν w366876 ν' hν r h3 d (ih r (lt_of_lt_of_le (Set.ncard_lt_ncard ?_ (Set.toFinite _)) (Nat.le_of_lt_succ hN)))
      exact ⟨fun a c => ⟨c.1, (w475049 a (w261365 c.2.1.ne') c.1).2 c.2.1 c.2.2, c.2.2⟩, fun c => d.neg.not_gt (c ⟨d.mem, d.pos, h3⟩).2.1⟩
    · exact b ν fun i a c => lt_of_le_of_ne (not_lt.1 fun e => h ⟨i, a, c, e⟩) (hμ i (w261365 c.ne') a).symm
theorem v674825 (Λ : v574918 l) : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
theorem w340474 (γ : w161820 H R) : g ∈ w938593 H Λ ⊤ ν ↔ w954675 H.L g ∧ g - 1 ∈ w681938 H R (v836415 Λ ν 0) :=
  ⟨fun h => (γ.w546453 (v674825 Λ)).ge h, fun h => (γ.w546453 (v674825 Λ)).le h⟩
theorem w255173 {S : Submonoid (w427199 n R)} {s : List (Fin n)} {a : w295602 n R} (h : ∀ i ∈ s, x H i (a i) ∈ S) : F H s a ∈ S :=
  list_prod_mem fun _ b => by obtain ⟨i, c, rfl⟩ := List.mem_map.1 b; exact h i c
theorem split (γ : w161820 H R) (h1 : H.wt i ∈ Λ) (h2 : 0 < H.wt i ⬝ᵥ ν) (hg : g ∈ w938593 H Λ ⊤ ν) :
    ∃ u ∈ U H ⊤ {v | v ∈ Λ ∧ 0 < v ⬝ᵥ ν ∧ v ≠ H.wt i}, ∃ a, g = u * x H i a := by
  classical
  obtain ⟨s, nd, hs⟩ : ∃ s : List (Fin n), s.Nodup ∧ ∀ a, a ∈ s ↔ a ≠ i ∧ H.wt a ∈ v836415 Λ ν 0 :=
    ⟨((Finset.univ.filter fun a => H.wt a ∈ v836415 Λ ν 0).erase i).toList, Finset.nodup_toList _, by simp⟩
  obtain ⟨a, ⟨-, rfl⟩, -⟩ := γ.v233583 (v674825 Λ) (s := s.concat i) (List.Nodup.concat (fun b => ((hs i).1 b).1 rfl) nd) (fun a => by
    rw [List.concat_eq_append, List.mem_append, List.mem_singleton, hs]
    by_cases f : a = i
    · exact iff_of_true (Or.inr f) (f ▸ ⟨h1, h2⟩)
    · simp [f]) ((w340474 γ).1 hg)
  refine ⟨F H s a, w255173 fun b c => ?_, a i, by simp [F]⟩
  obtain ⟨c1, c2⟩ := (hs b).1 c
  exact w676317 (w123341 c2) ⟨c2.1, c2.2, fun f => c1 (H.one _ _ f (w123341 c2))⟩ trivial
section
variable (γ : w161820 H R) (σ : Std H) {Z : Set (w427199 n R)}
  (w512847 : ∀ i j, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i + H.wt j = 0 → ∀ a, ∀ z ∈ Z, ∃ b, ∃ z' ∈ Z, x H i a * z = x H j b * z') (hμ : w682062 H Λ μ)
include γ σ w512847 hμ
theorem v516291 (hν : w682062 H Λ ν) (hg : g ∈ w938593 H Λ ⊤ ν) {z} (hz : z ∈ Z) : ∃ u ∈ w938593 H Λ ⊤ μ, ∃ z' ∈ Z, g * z = u * z' := by
  refine w623741 σ hμ (P := fun ν => ∀ g ∈ w938593 H Λ ⊤ ν, ∀ z ∈ Z, ∃ u ∈ w938593 H Λ ⊤ μ, ∃ z' ∈ Z, g * z = u * z')
    (fun i ν w366876 ν' _ _ _ d ih g hg z hz => ?_) (fun ν h g hg z hz => ⟨g, w466153 hg fun i _ b => ⟨b.1, h i b.1 b.2⟩, z, hz, rfl⟩) hν g hg z hz
  obtain ⟨j, e⟩ := w224517 σ i
  obtain ⟨v, w573381, a, rfl⟩ := split γ d.mem d.pos hg
  obtain ⟨b, z', hz', e1⟩ := w512847 i j (w261365 d.pos.ne') d.mem e a z hz
  rw [mul_assoc, e1, ← mul_assoc]
  exact ih _ (mul_mem (w466153 w573381 fun a _ c => ⟨c.1, (d.w000418 a (fun f => c.2.2 (by rw [f])) c.1 c.2.1).2⟩)
    (w747137 (w532924 e d.mem) (by have := d.neg; rw [w964868 e]; omega) trivial)) z' hz'
theorem v738330 (h1 : 1 ∈ Z) (hT : ∀ u, ∀ z ∈ Z, w150603 H u * z ∈ Z) (hg : g ∈ G H Λ ⊤) : ∃ u ∈ w938593 H Λ ⊤ μ, ∃ z ∈ Z, g = u * z := by
  have := w838960 (P := fun g => ∀ u ∈ w938593 H Λ ⊤ μ, ∀ z ∈ Z, ∃ u' ∈ w938593 H Λ ⊤ μ, ∃ z' ∈ Z, g * (u * z) = u' * z')
    (fun t _ u a z b => ?_) (fun i a b c _ u d z f => ?_) (fun a b pa pb u d z f => ?_) hg 1 (one_mem _) 1 h1
  · simpa using this
  · obtain ⟨y, w223984, y2⟩ := w793776 (w954821 t) a
    exact ⟨y, w223984, _, hT t z b, by rw [← mul_assoc, y2, mul_assoc]⟩
  · by_cases k : 0 < H.wt i ⬝ᵥ μ
    · exact ⟨_, mul_mem (w747137 b k trivial) d, z, f, (mul_assoc _ _ _).symm⟩
    obtain ⟨u1, p1, w617143, p2, w042049⟩ := v516291 γ σ w512847 hμ.v480196 hμ d f
    rw [w042049, ← mul_assoc]
    exact v516291 γ σ w512847 hμ hμ.v480196 (mul_mem (w747137 b (by have := hμ i a b; rw [dotProduct_neg]; omega) trivial) p1) p2
  · obtain ⟨u1, p1, w617143, p2, w042049⟩ := pb u d z f
    rw [mul_assoc, w042049]
    exact pa u1 p1 w617143 p2
end

abbrev w189449 (l : ℕ) := (Fin l → ℤ) ≃+ (Fin l → ℤ)
variable (H) in
def v174850 (w : w189449 l) (g : w427199 n R) : Prop := ∀ a b, H.wt a ≠ w (H.wt b) → g a b = 0
variable (H R) in
def w071842 (v : Fin l → ℤ) : w427199 n R := diagonal fun a => if H.wt a = v then 1 else 0
variable {w w' : w189449 l}
theorem v174850.v424999 (h : v174850 H w g) (v) : w071842 H R (w v) * g = g * w071842 H R v := Matrix.ext fun a b => by
  rw [w071842, w071842, diagonal_mul, mul_diagonal]
  by_cases f : H.wt a = w (H.wt b)
  · simp [f]
  · simp [h a b f]
theorem v174850.v308409 (h : v174850 H w g) (e : g * g' = 1) : v174850 H w.symm g' := fun a b f => by
  have : g' * w071842 H R (w (H.wt a)) = w071842 H R (H.wt a) * g' := by
    rw [← mul_one (g' * _), ← e, mul_assoc, ← mul_assoc _ g, h.v424999, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
  have := congrFun (congrFun this a) b
  rw [w071842, w071842, diagonal_mul, mul_diagonal, if_pos rfl, one_mul, if_neg fun z => f (by rw [z, w.symm_apply_apply]), mul_zero] at this
  exact this.symm
theorem v174850.mul (h : v174850 H w g) (h' : v174850 H w' g') : v174850 H (w'.trans w) (g * g') := fun a b f =>
  Matrix.mul_apply.trans (Finset.sum_eq_zero fun s _ => by
    by_cases k : H.wt s = w' (H.wt b)
    · rw [h a s (by rwa [k]), zero_mul]
    · rw [h' s b k, mul_zero])
theorem w153420 (h : g ∈ w681938 H R {0}) : v174850 H (.refl _) g := fun a b f => h a b (sub_ne_zero.2 f)
theorem w115973 (h : g ∈ T H A) : v174850 H (.refl _) g := by
  obtain ⟨u, -, rfl⟩ := w468405.1 h
  exact w153420 (w361759 (Set.mem_singleton _) _)
theorem v174850.v156606 (h : v174850 H w g) (h' : v174850 H w.symm g') : g' * g ∈ w681938 H R {0} := fun a b f =>
  h'.mul h a b fun z => f (by simpa [sub_eq_zero] using z)
theorem w536605 (h : g = g') (a b) : g a b = g' a b := by rw [h]
theorem w463425 [Nontrivial R] (e : g * g' = 1) (j) : ∃ i, g i j ≠ 0 := by
  by_contra! f
  simpa [Matrix.mul_apply, f] using w536605 (mul_eq_one_comm.1 e) j j
theorem v174850.v345744 (h : v174850 H w g) (hj : H.wt j ≠ 0) (e : H.wt i = w (H.wt j)) (a) (f : a ≠ i) : g a j = 0 :=
  h a j fun z => f (H.one _ _ (z.trans e.symm) (z ▸ (map_ne_zero_iff w w.injective).2 hj))
theorem v174850.conj (h : v174850 H w g) (hm : w954675 H.L g) (hj : H.wt j ≠ 0) (e : H.wt i = w (H.wt j)) (a : R) :
    g * x H j a = x H i (g i j * a) * g := w287013 (by rw [hm, v011509.v345744 (h.v345744 hj e), w758509, smul_mul_assoc]) a
theorem v174850.ex [Nontrivial R] (h : v174850 H w g) (γ : w161820 H R) (hg : g ∈ G H Λ A) (j) : ∃ i, H.wt i = w (H.wt j) ∧ H.wt i - H.wt j ∈ Λ := by
  obtain ⟨g', -, e⟩ := w086024 γ hg
  obtain ⟨i, hi⟩ := w463425 e j
  exact ⟨i, by_contra fun f => hi (h i j f), by_contra fun f => hi (w433694 hg i j f)⟩
def w785338 (v ν : Fin l → ℤ) (h : v ⬝ᵥ ν = 2) : w189449 l := AddEquiv.mk' (Function.Involutive.toPerm (fun s => s - (s ⬝ᵥ ν) • v) fun s => by
    simp only [sub_dotProduct, smul_dotProduct, h, smul_eq_mul]; module) fun s t => by
  show s + t - ((s + t) ⬝ᵥ ν) • v = s - (s ⬝ᵥ ν) • v + (t - (t ⬝ᵥ ν) • v)
  rw [add_dotProduct]; module
theorem w981999 {v : Fin l → ℤ} (h : v ⬝ᵥ ν = 2) (s) : w785338 v ν h s = s - (s ⬝ᵥ ν) • v := rfl
theorem w471465 (c : w129986 H i j m ν) (two : IsUnit (2 : R)) {p : R} (hp : 2 * p = m) :
    ad H.L R (ad H.L R (Pi.single i 1) *ᵥ Pi.single j 1) = diagonal fun a => ((H.wt a ⬝ᵥ ν : ℤ) : R) * p := by
  rw [w343292, w689330, w689330]
  ext s t
  have := congrArg (Int.cast : ℤ → R) (congrFun (congrFun c.w059037 s) t)
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, smul_eq_mul, smul_eq_mul,
    diagonal_apply] at this
  refine two.mul_left_cancel ?_
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, diagonal_apply]
  simp only [map_apply]
  push_cast at this
  rw [this, ← hp]
  split_ifs <;> ring
theorem small (γ : w161820 H R) {k : ℤ} (h0 : k ≠ 0) (h1 : -4 ≤ k) (h2 : k ≤ 4) : IsUnit (k : R) := by
  have : IsUnit ((12 : ℤ) : R) := by
    convert (γ.two.mul γ.two).mul γ.three using 1; norm_num
  refine isUnit_of_dvd_unit (Int.cast_dvd_cast _ _ ?_) this
  interval_cases k <;> first | exact (h0 rfl).elim | norm_num
theorem w349312 (γ : w161820 H R) (c : w129986 H i j m ν) {p a b : R} (hp : 2 * p = m) (e : p * a * b = -1) :
    v174850 H (w785338 _ ν c.two) (x H i a * x H j b * x H i a) := by
  have hi : H.wt i ≠ 0 := w261365 (by rw [c.two]; omega)
  have hj := w885192 c.w224517 hi
  have w367541 := w964868 c.w224517 ν
  have m1 := AddSubgroup.mem_zmultiples (H.wt i)
  have hg : x H i a * x H j b * x H i a ∈ G H (.zmultiples (H.wt i)) ⊤ :=
    mul_mem (mul_mem (w808477 hi m1 trivial) (w808477 hj (w532924 c.w224517 m1) trivial)) (w808477 hi m1 trivial)
  have D := w471465 c γ.two hp
  have hh := Ring.mul_inverse_cancel _ γ.two
  have q : ∀ s, ad H.L R (Pi.single s 1) *ᵥ ad H.L R (Pi.single i 1) *ᵥ Pi.single j 1 = -((((H.wt s ⬝ᵥ ν : ℤ) : R) * p) • (Pi.single s 1 : w295602 n R)) := fun s => by
    rw [w605519, D, w665387]
  have w087246 := q i
  have w105579 := q j
  have w358612 := w605519 (L := H.L) (R := R) (Pi.single j 1) (Pi.single i 1)
  rw [w367541] at w105579
  rw [c.two] at w087246 w105579
  obtain ⟨h, w766643⟩ : ∃ h, ad H.L R (Pi.single i 1) *ᵥ Pi.single j 1 = h := ⟨_, rfl⟩
  rw [w766643] at w087246 w105579 w358612 D
  have w139685 : ∀ s (a : R) v, x H s a *ᵥ v = v + a • ad H.L R (Pi.single s 1) *ᵥ v + (Ring.inverse 2 * a ^ 2) • ad H.L R (Pi.single s 1) *ᵥ ad H.L R (Pi.single s 1) *ᵥ v := fun s a v => by
    rw [x, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec, pow_two (ad H.L R (Pi.single s 1)), mulVec_mulVec]
  have w575353 : x H i a *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [w139685, w028367]; simp
  have r1 : x H i a *ᵥ h = h - (2 * p * a) • (Pi.single i 1 : w295602 n R) := by
    rw [w139685, w087246, mulVec_neg, mulVec_smul, w028367]; push_cast; module
  have r2 : x H j b *ᵥ h = h + (2 * p * b) • (Pi.single j 1 : w295602 n R) := by
    rw [w139685, w105579, mulVec_neg, mulVec_smul, w028367]; push_cast; module
  have w080042 : x H j b *ᵥ (h - (2 * p * a) • (Pi.single i 1 : w295602 n R)) = -h - (2 * p * a) • (Pi.single i 1 : w295602 n R) := by
    rw [mulVec_sub, mulVec_smul, r2, w139685, w358612, mulVec_neg, w105579]
    push_cast
    match_scalars <;> first | ring1 | linear_combination 2 * e | linear_combination (2 * p * b) * e + (2 * p ^ 2 * a * b ^ 2) * hh
  have w773159 := w165530 γ hg h
  rw [← mulVec_mulVec, ← mulVec_mulVec, r1, w080042, mulVec_sub, mulVec_neg, r1, mulVec_smul, w575353, neg_sub, sub_sub_cancel_left, w846479, D] at w773159
  intro s t f
  by_contra z
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (by_contra fun y => z (w433694 hg s t y) : H.wt s - H.wt t ∈ AddSubgroup.zmultiples (H.wt i))
  have w456038 := congrArg (· ⬝ᵥ ν) hk
  simp only [smul_dotProduct, sub_dotProduct, c.two, smul_eq_mul] at w456038
  have w747348 := c.w236842 s
  have w583709 := c.w236842 t
  have w126696 := congrFun (congrFun w773159 s) t
  rw [neg_mul, Matrix.neg_apply, mul_diagonal, diagonal_mul] at w126696
  refine z (((small γ (k := H.wt s ⬝ᵥ ν + H.wt t ⬝ᵥ ν) (fun y => f ?_) (by omega) (by omega)).mul
    (IsUnit.of_mul_eq_one (a := p) (-(a * b)) (by linear_combination -e))).mul_right_eq_zero.1 ?_)
  · rw [w981999, show H.wt t ⬝ᵥ ν = -k by omega, neg_smul, hk]; abel
  · push_cast; linear_combination w126696

end w581521.w476069.v011509
