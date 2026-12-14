import P.M82844
import P.M14301

set_option autoImplicit false
noncomputable section
namespace w581521.w367924
open Matrix w581521.L w581521.w380013 w476069
open w692049 (w555103)

variable {n l : ℕ} {H : w555103 n l} (σ : Std H)
include σ
theorem w374330 {w : w427199 n ℂ} (hm : w954675 H.L w) {y y' d} (e : w *ᵥ y = y') (c : y ∈ w617979 H ℂ {0}) (a : ad H.L ℂ y' = diagonal d)
    (r : ∀ i, H.wt i ≠ 0 → d i ≠ 0) : w ∈ w646443 H ℂ {0} := fun z p i q => by
  obtain ⟨t, ht⟩ := σ.w605435 c
  have := congrFun (hm.w059037 y z) i
  rw [e, a, mulVec_diagonal, show ad H.L ℂ y *ᵥ z = 0 from funext fun j => by
    rw [ht, v201174, mulVec_diagonal]
    exact mul_eq_zero.2 ((eq_or_ne (H.wt j) 0).imp (fun s => by simp [s, dotProduct]) (p j)), mulVec_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (r i q)
theorem w638869 (c : ℕ) (k : Type) [Field k] [CharZero k] : v364617 c (⊤ : Subring k) :=
  ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
open Classical in
theorem w033705 (w833695 : w476069.w744042) {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {x : w295602 n k} (s : w496833 (w196419 H.L.c k x)) :
    ∃ r ∈ G H ⊤ (⊤ : Subring k), ∃ r' ∈ G H ⊤ (⊤ : Subring k), r * r' = 1 ∧ r *ᵥ x ∈ w617979 H k {0} ∧ ∃ t, ad H.L k (r *ᵥ x) = v201174 H t ∧
      l ≤ (w196419 H.L.c k x).charpoly.natTrailingDegree ∧ ((w196419 H.L.c k x).charpoly.natTrailingDegree ≤ l →
        ∀ i, H.wt i ≠ 0 → (fun j => (H.wt i j : k)) ⬝ᵥ t ≠ 0) := by
  obtain ⟨c, -, hc⟩ := w833695 n l H σ
  have γ := (w858857 σ k).1
  obtain ⟨r, r1, r2⟩ := (hc ⊤ k (w638869 σ c k)).2.1 x s
  rw [w749008 γ.two] at r1
  obtain ⟨r', w080042, w773159, w126696⟩ := γ.w086024 r1
  obtain ⟨t, ht⟩ := σ.w605435 r2
  have q := w256329 (A := w196419 H.L.c k x) w126696 (show ad H.L k x * r' = r' * v201174 H t by
    rw [← ht, w954675.w819044 (γ.w667625 r1).2 w773159, ← mul_assoc, ← mul_assoc, w126696, one_mul])
  have u : (Finset.univ.filter fun i => H.wt i = 0) ⊆ Finset.univ.filter fun i => (fun j => (H.wt i j : k)) ⬝ᵥ t = 0 :=
    Finset.monotone_filter_right _ fun i _ p => by simp [p, dotProduct]
  rw [q]
  exact ⟨r, r1, r', w080042, w773159, r2, t, ht, σ.rank.ge.trans (Finset.card_le_card u), fun p i a b => a (Finset.mem_filter.1
    ((Finset.eq_of_subset_of_card_le u (p.trans σ.rank.ge)).ge (Finset.mem_filter.2 ⟨Finset.mem_univ i, b⟩))).2⟩
theorem v537254 (w833695 : w476069.w744042) (F : Subfield ℂ) (g : w427199 n F) (hg : g.map (algebraMap F ℂ) ∈ G H ⊤ (⊤ : Subring ℂ)) {P P' d} (e : P * P' = 1)
    (f : g.map (algebraMap F ℂ) * P = P * diagonal d) : ∃ ϱ ∈ G H ⊤ (⊤ : Subring ℂ), (∀ i j, IsAlgebraic F (ϱ i j)) ∧
      (∀ τ : ℂ ≃+* ℂ, (∀ a : F, τ a = a) → ϱ⁻¹ * ϱ.map τ ∈ N H ⊤ ⊤) ∧
      ∀ b ∈ G H ⊤ (⊤ : Subring ℂ), (∀ v, g.map (algebraMap F ℂ) *ᵥ v = v → b *ᵥ v = v) → ϱ⁻¹ * b * ϱ ∈ T H ⊤ := by
  classical
  obtain ⟨c, -, hc⟩ := w833695 n l H σ
  obtain ⟨γ, -, μ⟩ := w858857 σ ℂ
  obtain ⟨s, s1, t, t1, u, u1, s2, w753228⟩ := (hc ⊤ ℂ (w638869 σ c ℂ)).1 _ hg
  obtain ⟨s', w624511, -, w886459⟩ := γ.w086024 s1
  obtain ⟨y₁, d₁, w223984, y2, w501625, -⟩ := γ.v675756
  obtain ⟨w, -, rfl⟩ := v011509.w468405.1 t1
  have v1 := w132694 e f w886459 s2 w753228 (w512409 (ρ := 1) (w005267 ((v011509.w340474 γ.tow161820).1 u1).2 fun v p => p.2)) (v := y₁) (funext fun i => by
    rw [v011509.w150603, mulVec_diagonal]
    exact (eq_or_ne (H.wt i) 0).elim (fun p => by simp [p, v011509.w378349]) fun p => by rw [y2 i p, mul_zero])
  obtain ⟨y, w822701, w372155⟩ := v434556 (c := H.L.c) (g - 1) (v := s' *ᵥ y₁) (by rwa [w414368, w423749])
  rw [w256329 (A := w196419 H.L.c ℂ _) (d := d₁) w886459 (w223984 ▸ ((γ.w667625 w624511).2 y₁).symm :)] at w372155
  replace w372155 := w372155.trans ((Finset.card_le_card (Finset.monotone_filter_right _ fun i _ p => by_contra fun q =>
    (w501625 i q).ne_zero p)).trans σ.rank.le)
  let k := algebraicClosure F ℂ
  have : IsAlgClosed k := (algebraicClosure.isAlgClosure F ℂ).isAlgClosed
  rw [← w575435 (algebraMap F k), w600122] at w372155
  obtain ⟨r, r1, r', r2, w080042, w773159, t, w126696, -, w884570⟩ := w033705 σ w833695 ((v430934 σ.w825663).v675756 fun x p =>
    let ⟨_, _, _, _, _, _, _, _, q, _⟩ := w033705 σ w833695 p; w372155.trans q)
  let ψ := algebraMap k ℂ
  have two := (w858857 σ k).1.two
  replace r1 : r.map ψ ∈ _ := w558780 ψ two r1
  replace r2 : r'.map ψ ∈ _ := w558780 ψ two r2
  have al : ∀ i j, IsAlgebraic F (r'.map ψ i j) := fun i j => mem_algebraicClosure_iff.1 (r' i j).2
  replace w080042 : r.map ψ * r'.map ψ = 1 := by rw [← Matrix.map_mul, w080042]; simp
  have z : ψ ∘ (r *ᵥ algebraMap F k ∘ y) = r.map ψ *ᵥ algebraMap F ℂ ∘ y := w026011 ψ _ _
  replace w773159 : r.map ψ *ᵥ algebraMap F ℂ ∘ y ∈ w617979 H ℂ {0} := z ▸ fun i p => (congrArg ψ (w773159 i p)).trans ψ.map_zero
  let χ : (Fin l → ℤ) →+ ℂ := .mk' (fun v => ψ ((fun j => (v j : k)) ⬝ᵥ t)) fun a b => by
    simp only [Pi.add_apply, Int.cast_add, dotProduct, add_mul, Finset.sum_add_distrib, map_add]
  replace w126696 : ad H.L ℂ (r.map ψ *ᵥ algebraMap F ℂ ∘ y) = diagonal fun i => χ (H.wt i) :=
    z ▸ (w600122 (c := H.L.c) ψ _).symm.trans ((congrArg (Matrix.map · ψ) w126696).trans (diagonal_map ψ.map_zero))
  replace w884570 : ∀ i, H.wt i ≠ 0 → χ (H.wt i) ≠ 0 := fun i p => (map_ne_zero ψ).2 (w884570 w372155 i p)
  replace w822701 := (w807418 (algebraMap F ℂ)).2 w822701
  rw [w414368, w423749] at w822701
  have w616670 : ∀ τ : ℂ ≃+* ℂ, (∀ a : F, τ a = a) → τ.toRingHom ∘ algebraMap F ℂ ∘ y = algebraMap F ℂ ∘ y := fun τ p => funext fun i => p _
  clear z w372155
  generalize algebraMap F ℂ ∘ y = Y, r.map ψ = R, r'.map ψ = ϱ at *
  have w597132 : ϱ *ᵥ R *ᵥ Y = Y := by rw [mulVec_mulVec, mul_eq_one_comm.1 w080042, one_mulVec]
  refine ⟨ϱ, r2, al, fun τ p => ?_, fun b p q => ?_⟩ <;> rw [inv_eq_left_inv w080042]
  · have m : R * ϱ.map τ.toRingHom ∈ _ := mul_mem r1 (w558780 τ.toRingHom γ.two r2)
    have m' : R.map τ.toRingHom * ϱ ∈ _ := mul_mem (w558780 τ.toRingHom γ.two r1) r2
    obtain ⟨ω, hω⟩ := γ.v454453 μ (γ.w667625 m).2 (g' := R.map τ.toRingHom * ϱ)
      (v011509.w962140 w080042 (by rw [← Matrix.map_mul, mul_eq_one_comm.1 w080042]; simp))
      (w374330 σ (γ.w667625 m).2 (y := τ.toRingHom ∘ (R *ᵥ Y)) (by rw [← mulVec_mulVec, ← w026011, w597132, w616670 τ p])
        (fun i q => (congrArg τ (w773159 i q)).trans τ.map_zero) w126696 w884570)
      (w374330 σ (γ.w667625 m').2 (y' := τ.toRingHom ∘ (R *ᵥ Y)) (by rw [← mulVec_mulVec, w597132, w026011, w616670 τ p]) w773159
        ((w600122 (c := H.L.c) _ _).symm.trans ((congrArg (Matrix.map · τ.toRingHom) w126696).trans (diagonal_map τ.toRingHom.map_zero)))
        fun i q => (map_ne_zero τ.toRingHom).2 (w884570 i q))
    exact ⟨m, fun j q => (hω.ex γ.tow161820 m j).imp fun i s => hω.v345744 q s.1⟩
  · have m := mul_mem (mul_mem r1 p) r2
    refine w067822 σ χ (fun i s m m0 => smul_ne_zero m0.ne' (w884570 i s)) m fun a a' s => mul_left_cancel₀ s ?_
    have := congrFun₂ ((γ.w667625 m).2 (R *ᵥ Y)) a a'
    rw [← mulVec_mulVec, ← mulVec_mulVec, w597132, q Y w822701, w126696, mul_diagonal, diagonal_mul] at this
    exact (mul_comm _ _).trans this.symm
theorem w037559 (w833695 : w476069.w744042) (F : Subfield ℂ) {κ : Type} [Fintype κ] (j : Option κ → w427199 n ℂ)
    (m : ∀ a, j a ∈ G H ⊤ ⊤ ⊓ MonoidHom.mrange (algebraMap F ℂ).mapMatrix) (cm : ∀ a b, j a * j b = j b * j a) (s : ∀ a, w496833 (j a))
    {p : ℕ} (v : w692049.w793557 p) (hp : n + 1 < p) (w962180 : ∀ a i i', v.ν (((j (some a) - 1) ^ n) i i') ≤ (p : ℝ)⁻¹) :
    ∃ ϱ ∈ G H ⊤ (⊤ : Subring ℂ), (∀ i j, IsAlgebraic F (ϱ i j)) ∧
      (∀ τ : ℂ ≃+* ℂ, (∀ a : F, τ a = a) → ϱ⁻¹ * ϱ.map τ ∈ N H ⊤ ⊤) ∧ ∀ a, ϱ⁻¹ * j a * ϱ ∈ T H ⊤ := by
  obtain ⟨P, P', d, u, f⟩ := w839832 j cm s
  obtain ⟨_, ⟨g1, g, rfl⟩, γ, g2, w731638⟩ := w392675 _ (m none) (f none) (fun a => j (some a)) (fun a => d (some a)) Finset.univ fun a _ =>
    ⟨m _, f _, fun i _ => w454651 v.w173738 v.hp.1 v.hp.2 hp (w605760 v.w173738 u (w693102 (w594311 (f _)) n) (w962180 a) i)⟩
  obtain ⟨ϱ, r1, r2, w080042, w773159⟩ := v537254 σ w833695 F g g1 u g2
  refine ⟨ϱ, r1, r2, w080042, fun a => w773159 _ (m a).1 fun v t => w423749.1 (w613958 u (w594311 g2) (w594311 (f a))
    (fun i s => sub_eq_zero.2 ?_) (w423749.2 t))⟩
  cases a
  exacts [(w731638 i (sub_eq_zero.1 s)).1, (w731638 i (sub_eq_zero.1 s)).2 _ (Finset.mem_univ _)]
omit σ
theorem w739387 {p : ℕ} (e : Loc p) (w : v886995 e.W e.ϖ) (a : e.K) (q : e.v.ν a < 1) : e.v.ν a ≤ (p : ℝ)⁻¹ := by
  obtain ⟨-, w579066, w247127⟩ := w
  have m : ∀ a : e.K, a ∈ e.W ↔ e.v.ν a ≤ 1 := fun a => e.w285451 a
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (w247127.le ((IsLocalRing.mem_maximalIdeal ⟨a, (m a).2 q.le⟩).2 fun z => by
    obtain ⟨u, hu⟩ := z.exists_left_inv
    have : u.1.1 * a.1 = 1 := congrArg (fun x : e.W => x.1.1) hu
    have := congrArg e.v.ν this
    rw [map_mul, map_one] at this
    exact this.not_lt (mul_lt_one_of_nonneg_of_lt_one_right ((m _).1 u.2) (e.v.ν.nonneg _) q)))
  rw [← show u.1.1 * e.ϖ.1.1 = a.1 from congrArg (fun x : e.W => x.1.1) hu, map_mul, e.hϖ, ← e.v.hp.2]
  exact mul_le_of_le_one_left (e.v.ν.nonneg _) ((m _).1 u.2)
theorem tor (w833695 : w476069.w744042) (w644784 : w460388) : w804198 := fun s => ⟨s.s.N + 1, Nat.succ_pos _, fun p e he hp b S hb w582664 fb hS => by
  subst he
  have σ := e.hH.1
  obtain ⟨w247127, -, -, -, -, -, -, w187560⟩ := w644784.2 p e
  have w942977 : G e.H ⊤ e.W.toSubring ≤ G e.H ⊤ ⊤ :=
    sup_le (w935568 fun ν u _ _ => w202949 (w553200 ν trivial trivial)) (w185369 fun i a b _ _ => w808477 a b trivial)
  let j : Option S → w427199 e.s.N e.K := fun a => a.elim b Subtype.val
  have hj : ∀ a, j a ∈ G e.H ⊤ ⊤ ∧ w380013.w744042 (j a) ∧ (j a).map e.σ = j a := by
    rintro (_ | ⟨a, m⟩)
    exacts [⟨hb, w582664, fb⟩, ⟨w942977 (hS a m).1, (hS a m).2.1, (hS a m).2.2.1⟩]
  have cm : ∀ a a', j a * j a' = j a' * j a := by
    rintro (_ | ⟨a, m⟩) (_ | ⟨a', m'⟩)
    exacts [rfl, (hS a' m').2.2.2.1.symm, (hS a m).2.2.2.1, (hS a m).2.2.2.2.1 a' m']
  obtain ⟨ϱ, r1, r2, w080042, w773159⟩ := w037559 σ w833695 (e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)) (fun a => (j a).map e.K.subtype)
    (fun a => ⟨w558780 e.K.subtype two_ne_zero.isUnit (hj a).1, of fun i i' => ⟨j a i i', (j a i i').2,
      (e.hK.1 _).symm.trans (congrArg Subtype.val (congrFun₂ (hj a).2.2 i i'))⟩, Matrix.ext fun _ _ => rfl⟩)
    (fun a a' => by rw [← Matrix.map_mul, cm, Matrix.map_mul]) (fun a => w646350 _ (hj a).2.1) e.v hp fun a i i' => by
      rw [← w414368, ← Matrix.map_pow]; exact w739387 e w247127 _ ((hS _ a.2).2.2.2.2.2 i i')
  refine ⟨ϱ, ⟨r1, r2, fun τ t => w080042 τ fun a => sub_eq_zero.1 (e.v.ν.nonpos_iff.1 (le_of_forall_pos_le_add fun ε ε0 => ?_))⟩,
    ⟨fb, w773159 none⟩, fun a m => ⟨(hS a m).2.2.1, w773159 (some ⟨a, m⟩)⟩⟩
  obtain ⟨x, hx⟩ := (w187560 ⟨a.1, a.2.1⟩).1 (Subtype.ext ((e.hK.1 _).trans a.2.2)) ε ε0
  rw [show τ a - a = τ (a - x) - (a - x) by simp, zero_add]
  exact (v142819 e.v.w173738 ε0.le).sub_mem ((t _).trans_le hx.le) hx.le⟩

end w581521.w367924
