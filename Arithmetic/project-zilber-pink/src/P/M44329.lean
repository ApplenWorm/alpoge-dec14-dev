import P.M88712
set_option autoImplicit false
noncomputable section
namespace w581521.w476069.v011509
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R] {Λ : v574918 l} {A : Subring R} {Ψ w306442 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : w427199 n R}

variable (H A) in
def w689164 (Q : Fin n → R → Prop) (N : ℕ) (g : w427199 n R) : Prop := ∃ s : List (Fin n × R), s.length ≤ N ∧ (∀ p ∈ s, Q p.1 p.2) ∧
  ∃ t ∈ T H A, g = (s.map fun p => x H p.1 p.2).prod * t
variable {Q Q' : Fin n → R → Prop} {N N' : ℕ} {s : List (Fin n)}
theorem w689164.mono (h : w689164 H A Q N g) (e : N ≤ N') (k : ∀ i a, Q i a → Q' i a) : w689164 H A Q' N' g :=
  let ⟨s, a, b, c⟩ := h; ⟨s, a.trans e, fun p q => k _ _ (b p q), c⟩
theorem w689164.tor (h : g ∈ T H A) : w689164 H A Q 0 g := ⟨[], le_rfl, by simp, g, h, by simp⟩
theorem w689164.F {a : w295602 n R} (h : ∀ i ∈ s, Q i (a i)) : w689164 H A Q s.length (F H s a) :=
  ⟨s.map fun i => (i, a i), by simp, by simpa using h, 1, one_mem _, by rw [List.map_map, mul_one]; rfl⟩
theorem w102283 (u : Fin l → Rˣ) (s : List (Fin n × R)) : w150603 H u * (s.map fun p => x H p.1 p.2).prod =
    ((s.map fun p => (p.1, (v157470 u (H.wt p.1)).1 * p.2)).map fun p => x H p.1 p.2).prod * w150603 H u := by
  induction s with
  | nil => simp
  | cons p s ih => simp only [List.map_cons, List.prod_cons]; rw [← mul_assoc, w971572, mul_assoc, ih, mul_assoc]
theorem w689164.mul (k : ∀ i a, ∀ r ∈ A, Q i a → Q i (r * a)) (h : w689164 H A Q N g) (h' : w689164 H A Q N' g') : w689164 H A Q (N + N') (g * g') := by
  obtain ⟨s, a, b, t, c, rfl⟩ := h
  obtain ⟨s', a', b', t', c', rfl⟩ := h'
  obtain ⟨u, d, rfl⟩ := w468405.1 c
  refine ⟨s ++ s'.map fun p => (p.1, (v157470 u (H.wt p.1)).1 * p.2), by simpa using add_le_add a a', fun p q => ?_, _, mul_mem c c', ?_⟩
  · rcases List.mem_append.1 q with q | q
    · exact b p q
    · obtain ⟨p, r, rfl⟩ := List.mem_map.1 q
      exact k _ _ _ (w341480 d _).1 (b' p r)
  · rw [List.map_append, List.prod_append, mul_assoc, ← mul_assoc (w150603 H u), w102283, mul_assoc, mul_assoc]
variable (H A) in
def w828684 (S : Set (Fin n)) (i : Fin n) (a : R) : Prop := H.wt i ≠ 0 ∧ i ∈ S ∧ a ∈ A
theorem v556037 {S} (i) (a : R) : ∀ r ∈ A, w828684 H A S i a → w828684 H A S i (r * a) := fun _ p q => ⟨q.1, q.2.1, mul_mem p q.2.2⟩
theorem w689164.G (h : w689164 H A (w828684 H A {i | H.wt i ∈ Λ}) N g) : g ∈ G H Λ A := by
  obtain ⟨s, -, b, t, c, rfl⟩ := h
  refine mul_mem (list_prod_mem fun _ q => ?_) (w202949 c)
  obtain ⟨p, r, rfl⟩ := List.mem_map.1 q
  exact w808477 (b p r).1 (b p r).2.1 (b p r).2.2
theorem w566256 (Ψ : Set (Fin l → ℤ)) : ∃ s : List (Fin n), s.Nodup ∧ s.length ≤ n ∧ ∀ i, i ∈ s ↔ H.wt i ∈ Ψ := by
  classical
  exact ⟨(Finset.univ.filter fun i => H.wt i ∈ Ψ).toList, Finset.nodup_toList _,
    (Finset.nodup_toList _).length_le_card.trans_eq (Fintype.card_fin n), by simp⟩
theorem w616895 (γ' : w161820 H A) (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ v836415 Λ ν 0) (h : g ∈ w938593 H Λ A ν) :
    ∃ a : w295602 n R, (∀ i, a i ∈ A) ∧ (∀ i, i ∉ s → a i = 0) ∧ g = F H s a := by
  obtain ⟨g, h0, rfl⟩ := (w439268 A γ'.two _).ge h
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ'.v233583 (v674825 Λ) nd hs ((w340474 γ').1 h0)
  refine ⟨fun i => a i, fun i => (a i).2, fun i b => congrArg Subtype.val (a1 i b), ?_⟩
  show A.subtype.mapMatrix (F H s a) = _
  rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => w124579 _ γ'.two i _)
theorem w689164.w938593 (γ' : w161820 H A) (h : g ∈ w938593 H Λ A ν) (k : ∀ i, H.wt i ∈ v836415 Λ ν 0 → ∀ a ∈ A, Q i a) : w689164 H A Q n g := by
  obtain ⟨s, nd, e, hs⟩ := w566256 (H := H) (v836415 Λ ν 0)
  obtain ⟨a, a1, -, rfl⟩ := w616895 γ' nd hs h
  exact (w689164.F fun i b => k i ((hs i).1 b) _ (a1 i)).mono e fun _ _ => id
theorem w762529 {ω : w707904 l} (h : ω ∈ w104045 H Λ) : ∃ N, ∀ (R : Type) [CommRing R] (A : Subring R), w112899 H A →
    ∃ (g : w427199 n R) (w : w189449 l), v174850 H w g ∧ (∀ v, w v = ω v) ∧ w689164 H A (w828684 H A {i | H.wt i ∈ Λ}) N g := by
  unfold w104045 at h
  induction h using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨i, j, m, ν, c, h, rfl⟩ := h
    refine ⟨3, fun R _ A γ => ?_⟩
    have hi : H.wt i ≠ 0 := w261365 (by rw [c.two]; omega)
    obtain ⟨m', _, c', u⟩ := γ.w255345 i j hi c.w224517
    obtain ⟨b, p, q⟩ := γ.w416230 c (by rwa [c.w470404, ← c'.w470404])
    refine ⟨_, _, q, fun _ => rfl, [(i, 1), (j, b), (i, 1)], le_rfl, ?_, 1, one_mem _, by simp [mul_assoc]⟩
    have r : w828684 H A {i | H.wt i ∈ Λ} i 1 := ⟨hi, h, one_mem _⟩
    have r' : w828684 H A {i | H.wt i ∈ Λ} j b := ⟨w885192 c.w224517 hi, w532924 c.w224517 h, p⟩
    simp [r, r']
  | one => exact ⟨0, fun R _ A _ => ⟨1, _, w115973 (one_mem (T H A)), fun _ => rfl, .tor (one_mem _)⟩⟩
  | mul _ _ _ _ a b =>
    obtain ⟨N, a⟩ := a
    obtain ⟨N', b⟩ := b
    refine ⟨N + N', fun R _ A γ => ?_⟩
    obtain ⟨g, w, a1, a2, a3⟩ := a R A γ
    obtain ⟨g', w', w747348, w583709, w462446⟩ := b R A γ
    exact ⟨_, _, a1.mul w747348, fun v => by rw [AddEquiv.trans_apply, a2, w583709]; rfl, a3.mul v556037 w462446⟩
variable (H) in
theorem w395860 : ∃ N, ∀ (Λ : v574918 l) (R : Type) [CommRing R] [Nontrivial R] (A : Subring R), w112899 H A → ∀ g ∈ w247045 H Λ A,
    w689164 H A (w828684 H A {i | H.wt i ∈ Λ}) N g := by
  let P : Set (Fin n) × (Fin n → Fin n) → ℕ → Prop := fun p N => ∀ (R : Type) [CommRing R] (A : Subring R), w112899 H A →
    ∃ (g : w427199 n R) (w : w189449 l), v174850 H w g ∧ (∀ j, H.wt (p.2 j) = w (H.wt j)) ∧ w689164 H A (w828684 H A p.1) N g
  have : ∀ p, ∃ N, (∃ N, P p N) → P p N := fun p => (em (∃ N, P p N)).elim (fun ⟨N, h⟩ => ⟨N, fun _ => h⟩) fun h => ⟨0, fun z => (h z).elim⟩
  choose M hM using this
  obtain ⟨N, hN⟩ := Finite.exists_le M
  refine ⟨N, fun Λ R _ _ A γ' g ⟨a, w, b, ω, c, d⟩ => ?_⟩
  have γ := γ'.map A.subtype
  choose f hf using b.ex γ.tow161820 a
  obtain ⟨w966260, h1⟩ := w762529 c
  obtain ⟨w586492, w579066, p, q, r⟩ := hM ({i | H.wt i ∈ Λ}, f) ⟨w966260, fun R _ A γ => let ⟨g, w, p, q, r⟩ := h1 R A γ
    ⟨g, w, p, fun j => by rw [q, ← d]; exact (hf j).1, r⟩⟩ R A γ'
  obtain ⟨t, t1, rfl⟩ := γ.v687809 γ'.two a r.G (fun s t z => b s t (by rwa [← (hf t).1, q])) p
  exact (r.mul v556037 (.tor t1)).mono (hN _) fun _ _ => id
theorem w770310 (ν) (ϖ : Rˣ) (s : List (Fin n)) (a : w295602 n R) :
    H.w857491 ν ϖ * F H s a = F H s (fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i) * H.w857491 ν ϖ := by
  induction s with
  | nil => simp [F]
  | cons i s ih => simp only [F, List.map_cons, List.prod_cons] at ih ⊢; rw [← mul_assoc, w382173, mul_assoc, ih, mul_assoc]
theorem w545267 (γ : w161820 H R) (γ' : w161820 H A) (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ v836415 Λ ν 0) {a : w295602 n R} (h : ∀ i, i ∉ s → a i = 0)
    (e : ∀ i j, F H s a i j ∈ A) (i) : a i ∈ A := by
  have p := (γ.w040839 (v674825 Λ) (fun i => (hs i).1) a).1
  obtain ⟨b, w747348, w583709⟩ := w616895 γ' nd hs (w935453 γ γ' ((w340474 γ).2 p) e)
  rw [(γ.v233583 (v674825 Λ) nd hs p).unique ⟨h, rfl⟩ w583709]
  exact w747348 i

theorem w456941 (w641148 : w710439) : w602351 := fun n l H σ => by
  obtain ⟨c, hc⟩ := w948242 w641148 σ
  obtain ⟨N, hN⟩ := w395860 H
  refine ⟨c + N + 5 * n + 1, by omega, fun Λ K _ O ϖ hϖ ok ν k hk h => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.v791575
  have γ := (γ'.map O.toSubring.subtype).tow161820
  have W : ∀ {Λ g}, g ∈ G H Λ O.toSubring → w689164 H O.toSubring (w828684 H O.toSubring {i | H.wt i ∈ Λ}) (n + N + (n + 0 + n)) g := fun {Λ g} hg => by
    obtain ⟨u, a1, s, a2, v, a3, t, w560602, v', w531508, rfl⟩ := γ'.w001357 (b Λ) (w546576 σ) (w546576 σ) hg
    have p : ∀ {ν g}, g ∈ w938593 H Λ O.toSubring ν → w689164 H O.toSubring (w828684 H O.toSubring {i | H.wt i ∈ Λ}) n g := fun h =>
      .w938593 γ'.tow161820 h fun i p a q => ⟨w123341 p, p.1, q⟩
    exact ((p a1).mul v556037 (hN Λ K _ γ' s a2)).mul v556037 (((p a3).mul v556037 (.tor w560602)).mul v556037 (p w531508))
  let Q : Fin n → K → Prop := fun i a => H.wt i ≠ 0 ∧ H.wt i ∈ Λ ∧ a ∈ O.toSubring ∧ (ϖ ^ (-(H.wt i ⬝ᵥ ν))).1 * a ∈ O.toSubring
  show w689164 H O.toSubring Q _ k
  by_cases z : ϖ⁻¹.1 ∈ O.toSubring
  · exact (W hk).mono (by omega) fun i a q => ⟨q.1, q.2.1, q.2.2,
      mul_mem (zpow_mem (show ϖ ∈ O.toSubring.toSubmonoid.units from ⟨hϖ, z⟩) _).1 q.2.2⟩
  have w693447 : ∀ i a, ∀ r ∈ O.toSubring, Q i a → Q i (r * a) := fun i a r p q =>
    ⟨q.1, q.2.1, mul_mem p q.2.2.1, by rw [mul_left_comm]; exact mul_mem p q.2.2.2⟩
  obtain ⟨u, a1, m, a2, u', a3, rfl⟩ := γ'.v477196 (ν := -ν) (b Λ) hk fun s t f r r1 r2 => by
    have := mul_mem (w740360 γ'.two h s t) r1
    rw [w555103.w857491, w555103.w857491, mul_diagonal, diagonal_mul, mul_right_comm, mul_assoc _ _ r, r2, mul_one, ← Units.val_mul, ← _root_.zpow_add,
      w904076 hϖ z] at this
    rw [sub_dotProduct, dotProduct_neg (H.wt t)] at f
    omega
  have pi := w082909 (H := H) ν ϖ
  have w476996 : ∀ v ∈ w095070 Λ (-ν), v ⬝ᵥ ν = 0 := fun v p => neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (w844146.1 p).2)
  have lo : ∀ {i}, H.wt i ∈ v836415 Λ (-ν) 0 → H.wt i ⬝ᵥ ν ≤ 0 := fun p => by have := p.2; rw [dotProduct_neg] at this; omega
  have h1 : w007812 H Λ O.toSubring (m * (u' * H.w857491 ν ϖ)) (H.w857491 ν ϖ) :=
    ((w927146 hϖ a3 fun i _ p => ⟨p.1, lo p⟩).mul m).trans ⟨m, w359530 inf_le_left a2, w396951 a2 w476996 ϖ⟩
  obtain ⟨w303567, w824431, w353047⟩ := ((h1.symm γ).mul (H.w857491 (-ν) ϖ * u)).trans (c := 1) ⟨_, h, by simp only [mul_assoc, one_mul]⟩
  obtain ⟨s, nd, e, hs⟩ := w566256 (H := H) (v836415 Λ (- -ν) 0)
  obtain ⟨a, p1, p2, rfl⟩ := w616895 γ'.tow161820 nd hs a1
  rw [w770310, mul_assoc, mul_eq_one_comm.1 pi, mul_one, one_mul] at w353047
  have w042049 := w545267 γ γ'.tow161820 nd hs (fun i q => by rw [p2 i q, mul_zero]) (w353047 ▸ w740360 γ'.two w824431)
  refine ((((w689164.F fun i q => ⟨w123341 ((hs i).1 q), ((hs i).1 q).1, p1 i, dotProduct_neg (H.wt i) ν ▸ w042049 i⟩).mono e fun _ _ => id).mul w693447
    ((W a2).mono le_rfl fun i a q => ⟨q.1, (w844146.1 q.2.1).1, q.2.2, mul_mem (w910959 hϖ (by rw [w476996 _ q.2.1]; omega)) q.2.2⟩)).mul w693447
    (.w938593 γ'.tow161820 a3 fun i p a q => ⟨w123341 p, p.1, q, mul_mem (w910959 hϖ (neg_nonneg.2 (lo p))) q⟩)).mono (by omega) fun _ _ => id

end w581521.w476069.v011509
