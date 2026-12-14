import P.M78877
import P.M90223
import P.M09462
import P.M87958
import P.M61630

set_option autoImplicit false
noncomputable section
namespace w399838.M.w342249
open w581521 w581521.w397618 w581521.w397618.w534253 w581521.v169275 w581521.w243304 Matrix MvPolynomial w060607
attribute [local irreducible] w857491
variable {R R' : ℕ} {V V' : ValuationSubring ℂ} {κ ι : Type}
section
variable {α β γ : Type} [v405338 ℂ α] [v405338 ℂ β] [v405338 ℂ γ] {a a' : α}
def w588642 (V : ValuationSubring ℂ) (a : α) (V' : ValuationSubring ℂ) (a' : α) : Prop := ∀ i j : Option (v405338.ι ℂ α),
  V.valuation (i.elim 1 (v405338.e a)) ≤ V.valuation (j.elim 1 (v405338.e a)) ↔ V'.valuation (i.elim 1 (v405338.e a')) ≤ V'.valuation (j.elim 1 (v405338.e a'))
def w719490 (χ : Finset (κ →₀ ℕ)) (V : ValuationSubring ℂ) (w : κ → ℂ) : Prop := (∀ i, V.valuation (w i) ≤ V.valuation 1) ∧
  ∃ c ∈ χ, ∀ i ∈ c.support, V.valuation 1 ≤ V.valuation (w i)
theorem w588642.v958648 (h : w588642 V a V' a') (χ : Finset (κ →₀ ℕ)) (k : κ → v405338.ι ℂ α) : w719490 χ V (v405338.e a ∘ k) ↔ w719490 χ V' (v405338.e a' ∘ k) :=
  (forall_congr' fun i => h (some (k i)) none).and (exists_congr fun _ => and_congr_right' (forall₂_congr fun i _ => h none (some (k i))))
theorem v159054 (b : w524132 R) (c : v811181 ℂ α ≤ R) {G : α → Prop} (g : w671894 R G) {Φ : ValuationSubring ℂ → α → Prop}
    (φ : ∀ V a V' a', w588642 V a V' a' → Φ V a → Φ V' a') (h : w274932 fun _ V => ∀ a, G a → Φ V a) : Ab (A 2 R) fun _ V => ∀ a, G a → Φ V a := by
  have l := w214441 1 R
  have b' : 65536 ≤ R := b
  refine K.v783589.v863990 _ (fun V _ => ∀ a, G a → Φ V a) (b'.trans (w214441 2 R)) (fun w _ w' _ e s a' u => ?_) fun n => ?_
  · obtain ⟨a, e⟩ := K.v783589.w704239 Unit α (A 1 R) (b'.trans l) (Nat.zero_le _) (c.trans l) w' () w () (fun P Q p q => (e P Q p q).symm) a'
    replace e : Eqv w884241 (A 1 R) w' a' w a := w831394 (a := ((), a')) (a' := ((), a)) e
    have k : ∀ i : Option (v405338.ι ℂ α), v071449 (A 1 R) (i.elim (C ((1 : ℤ) : ℂ)) X : MvPolynomial _ ℂ) ∧
        ∀ a : α, w399838.ev a (i.elim (C ((1 : ℤ) : ℂ)) X) = i.elim 1 (v405338.e a) := by
      rintro (_ | i)
      exacts [⟨w907492 (w511838 (abs_le.2 ⟨by omega, by omega⟩) (by omega)), fun _ => by simp [w399838.ev]⟩, ⟨w913296 (by omega) i, fun _ => eval_X _⟩]
    refine φ _ a _ a' (fun i j => ?_) (s a (g () a' () a (fun P Q p q => ?_) u))
    · rw [← (k i).2, ← (k i).2, ← (k j).2, ← (k j).2]; exact (e _ _ (k i).1 (k j).1).symm
    · simpa [w884241, w864701, w399838.ev, sub_eq_zero] using e _ _ (w172116 (w419881.w789778 p q (by omega)) (w461592 b)) (w907492 (w031921 (by omega)))
  obtain ⟨N, o, h⟩ := h
  obtain ⟨p, u, v⟩ := Nat.exists_infinite_primes (n + N + 1)
  have := (Ideal.span_singleton_prime (Int.natCast_ne_zero.2 v.ne_zero)).2 (Nat.prime_iff_prime_int.1 v)
  obtain ⟨W, w⟩ := v974137.T.v485645 (Int.castRingHom ℂ).injective_int (.span {(p : ℤ)})
  replace w : W.valuation p < 1 := by simpa using (w p).2.2 (Ideal.mem_span_singleton_self _)
  exact ⟨p, v, by omega, W, w, h p v (Nat.not_dvd_of_pos_of_lt o (by omega)) W w⟩
theorem w504751 {b : β} (h : w816339 ℂ R a b) (l : R ≤ R') : w816339 ℂ R' a b := fun j => (h j).imp fun _ h => ⟨w172116 h.1 l, h.2⟩
theorem w230127 {b : β} {c : γ} (h : w816339 ℂ R b c) : w816339 ℂ R (a, b) c := fun j => by
  obtain ⟨P, p, q, t, u⟩ := h j
  have e : ∀ t : ℂ, w399838.ev ((a, b), t) (rename (Sum.map .inr id) P) = w399838.ev (b, t) P := fun t =>
    (eval_rename _ _ P).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
  exact ⟨_, w100780 (Sum.inr_injective.sumMap Function.injective_id) p, (e _).trans q, t, (e t).trans_ne u⟩
theorem w405148 [Fintype κ] : v811181 ℂ (κ → ℂ) = Fintype.card κ := (Fintype.card_prod κ Unit).trans (by simp)
theorem w738066 [Fintype κ] [Fintype ι] (p : Fintype.card κ ≤ R) (q : Fintype.card ι ≤ R) : v811181 ℂ ((κ → ℂ) × (ι → ℂ)) ≤ A 1 R :=
  (Fintype.card_sum.trans_le (add_le_add (w405148.trans_le p) (w405148.trans_le q))).trans
    (le_trans (by omega) ((w419881.v799560 le_rfl).trans (ack_le_ack (by omega) (le_refl R))))
end
theorem w532418 {P} (h : Ab R P) (l : R ≤ R') : Ab R' P := fun p a b => h p a (l.trans_lt b)
variable {T T₁ : w534253} {m m' : T.w558391} {f : T.R} {x : T.X}
theorem w249396 (h : v132643 m R) (l : R ≤ R') : v132643 m R' := ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l,
  h.2.2.2.2.1.trans l, fun _ _ _ _ e => h.2.2.2.2.2 _ _ _ _ (w419881.w554892 e l)⟩
theorem w657114 (h : v785579 m R f) (l : R ≤ R') : v785579 m R' f :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).imp fun _ k => ⟨w172116 k.1 l, k.2⟩, h.2.2.2⟩
theorem w074953 : m.w300491 V x ↔ w719490 m.χ V (w594299 m x) := by
  simp only [w719490, map_one, w558391.w300491, ← V.valuation_le_one_iff]
  refine and_congr_right fun h => exists_congr fun c => and_congr_right' ?_
  simp only [w558391.v454453, Finsupp.prod, map_prod, map_pow]
  exact (Finset.prod_eq_one_iff_of_le_one' fun i _ => pow_le_one₀ zero_le' (h i)).trans (forall₂_congr fun i a =>
    (pow_eq_one_iff_of_nonneg zero_le' (Finsupp.mem_support_iff.1 a)).trans (h i).ge_iff_eq.symm)
theorem w863625 {m₁ : T₁.w558391} (φ : T.R →ₐ[w340002] T₁.R) (a : ∀ i, φ (m.z i) ∈ m₁.B V ⊥) (h : f ∈ m.B V ⊥) : φ f ∈ m₁.B V ⊥ :=
  have k : ∀ f ∈ m.A V ⊤, φ f ∈ m₁.B V ⊥ := m.w349825 (S := (m₁.B V ⊥).comap (φ : T.R →+* T₁.R))
    (fun c h => show φ _ ∈ m₁.B V ⊥ from φ.commutes c ▸ m₁.w152723 bot_le (m₁.w320738 h)) a
  m₁.w708764.2 ⟨fun g u => by rw [Subgroup.mem_bot.1 u, map_one]; rfl, isIntegral_trans (A := integralClosure (m₁.A V ⊤) T₁.R) _
    ((m.w708764.1 h).2.map_of_comp_eq (((φ : T.R →+* T₁.R).comp (m.A V ⊤).subtype).codRestrict _ fun b => (m₁.w708764.1 (k _ b.2)).2)
      (φ : T.R →+* T₁.R) rfl)⟩
theorem v153280 (g : T.G) (f : T.R) : T.ρ g (T.ρ g⁻¹ f) = f := by rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
theorem w133477 (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g⁻¹ f) = T.ev (g • x) f := by rw [← T.w231077 g, v153280]
theorem v892529 (m : T.w558391) (f : T.R) (x : T.X) : {b | ∃ y, w594299 m y = w594299 m x ∧ T.ev y f = b}.Finite := by
  obtain ⟨P, a, b, c⟩ := m.v294300 f
  refine (Polynomial.finite_setOf_isRoot (a.map (T.ev x : T.R →+* ℂ)).ne_zero).subset ?_
  rintro _ ⟨y, e, rfl⟩
  rw [show P.map (T.ev x : T.R →+* ℂ) = P.map (T.ev y : T.R →+* ℂ) from Polynomial.ext fun n => by
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    exact Algebra.adjoin_le (S := AlgHom.equalizer (T.ev x) (T.ev y)) (by rintro _ ⟨i, rfl⟩; exact (congrFun e i).symm) ((m.full _).1 (c n).1)]
  exact Polynomial.IsRoot.map b
variable {F : ℕ → ℕ} (g : w265480 F)
include g
theorem w020604 (j : ℕ) (x : ℕ) (h : j ≤ 9 := by omega) : A j x ≤ F x := (w894628 h x).trans (g.le x)
theorem v817048 (j : ℕ) (h : j ≤ 99 := by omega) : F^[j] R ≤ w733626 F R := Function.monotone_iterate_of_id_le (w020604 g 0) h R
theorem w779923 (w341874 : w447751 F) (h : v132643 m R) [Fintype ι] (u : ι → T.R) (c : Fintype.card ι ≤ R) (s : ∀ i, v785579 m R (u i))
    (Φ : ValuationSubring ℂ → (m.κ → ℂ) × (ι → ℂ) → Prop) (φ : ∀ V a V' a', w588642 V a V' a' → Φ V a → Φ V' a')
    (a : w274932 fun _ V => ∀ x, Φ V (w594299 m x, fun i => T.ev x (u i))) : Ab (F (F R)) fun _ V => ∀ x, Φ V (w594299 m x, fun i => T.ev x (u i)) :=
  fun p b d V e x => w532418 (v159054 (le_trans h.1 (w020604 g 0 R)) ((w738066 h.2.1 c).trans (w020604 g 1 R)) (w341874 T m R h ι u c s) φ
    (w339835.w057683 a fun _ _ k => Set.forall_mem_range.2 k)) (w020604 g 2 _) p b d V e _ ⟨x, rfl⟩
theorem w375114 (w341874 : w447751 F) : w675701 (w733626 F) := fun T m R h ι _ f u c a b P e o => by
  subst e
  exact w532418 (w779923 g w341874 (w249396 h (w020604 g 0 R)) (fun o : Option ι => o.elim f u) (Fintype.card_option.trans_le
    ((c.trans_lt (lt_ack_right 6 R)).trans_le (w020604 g 1 R))) (by rintro (_ | i); exacts [w657114 a (w020604 g 0 R), w657114 (b i) (w020604 g 0 R)])
    (fun V w => ∃ i, V.valuation (w.2 none) ≤ V.valuation (w.2 (some i)))
    (fun _ _ _ _ k => .imp fun i => (k (some (.inr (none, ()))) (some (.inr (some i, ())))).1) o) (v817048 g 3)
theorem w883369 (w415444 : w581521.w243304.w792789) (en : w530540 F) (w341874 : w447751 F) : M.w792789 (w733626 F) := fun T₁ m₁ R h T m L h' l p a b V c => by
  have e : ∀ V y j, (∃ t : ℂˣ, t.1 = L.s j y ∧ m.w300491 V (t • L.l y)) ↔ w719490 m.χ V fun i => T₁.ev y (L.lam j (m.z i)) := fun V y j => by
    refine ⟨fun ⟨t, u, v⟩ => by simp only [w339835.w488643 L u]; exact w074953.1 v, fun v => ?_⟩
    obtain ⟨c, u, w⟩ := v.2
    obtain ⟨i, k⟩ := Finsupp.support_nonempty_iff.2 fun o : c = 0 => m.w872670.1.ne' ((m.w872670.2 c u).symm.trans (by rw [o, map_zero]))
    have n : L.s j y ≠ 0 := fun o => by simpa [(L.ev.2 j 1 _ (m.w617143 i)).2 y, o] using w i k
    simp only [w339835.w488643 L (t := .mk0 _ n) rfl] at v
    exact ⟨.mk0 _ n, rfl, w074953.2 v⟩
  refine ⟨fun j f => w863625 _ fun i => w532418 ((en T₁ m₁ R h _).2 (l.2 j i)).2.1 (v817048 g 0) p a b V c, fun y k => ?_⟩
  exact (w532418 (w779923 g w341874 (w249396 h (w020604 g 0 R)) (fun i : Fin L.N × m.κ => L.lam i.1 (m.z i.2)) ((Fintype.card_prod _ _).trans_le
    ((w419881.w019502 ((Fintype.card_fin _).trans_le l.1) h'.2.1).trans ((w461592 (k := 1) h.1).trans (w020604 g 1 R))))
    (fun i => w657114 (l.2 i.1 i.2) (w020604 g 0 R)) (fun V w => w719490 m₁.χ V w.1 → ∃ j, w719490 m.χ V fun i => w.2 (j, i))
    (fun _ _ _ _ k u v => (u ((k.v958648 _ fun i => .inl (i, ())).2 v)).imp fun j => (k.v958648 _ fun i => .inr ((j, i), ())).1)
    (w339835.w057683 (w415444 T T₁ m m₁ L).1 fun _ V k y u => (k.2 y (w074953.2 u)).imp fun j => (e V y j).1)) (v817048 g 3) p a b V c y
      (w074953.1 k)).imp fun j => (e V y j).2
end w399838.M.w342249
