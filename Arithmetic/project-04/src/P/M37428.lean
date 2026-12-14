import P.M97993
import P.M80409

set_option autoImplicit false
noncomputable section
namespace w258468.w436639.C
open IntermediateField w740347.w196953.J Submodule w803620 w803620.w186228.w599178
open Set (range)
variable {k F K S β σ κ ι : Type} [Field k] [Field F] [Field K] [Field S] [Algebra F K] [Algebra K S] [Algebra F S] [IsScalarTower F K S] {Ψ : ℕ → ℕ → Submodule F S}
  (one : 1 ∈ Ψ 0 0) (mul : ∀ c d c' d', Ψ c d * Ψ c' d' ≤ Ψ (c + c') (d + d'))
theorem w447470 {Ξ : S} (z : Ξ ≠ 0) (n : ℕ) (s₀ s₁ ρ l t X v P J H Θ : S) : (s₀ * (ρ * Ξ * (X * (l * t) * X * v))) ^ (n + 1) * P * J / (s₁ * (Ξ * H)) / Θ =
    s₀ ^ (n + 1) / s₁ * ((ρ * Ξ) ^ n * ρ * (H⁻¹ * (P * (J / Θ)) * (l * X ^ 2) ^ (n + 1) * v ^ (n + 1)) * t ^ (n + 1)) := by
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination s₀ ^ (n + 1) * s₁⁻¹ * ((ρ * Ξ) ^ n * ρ * (H⁻¹ * (P * (J * Θ⁻¹)) * (l * X ^ 2) ^ (n + 1) * v ^ (n + 1)) * t ^ (n + 1)) * mul_inv_cancel₀ z
include one mul
omit [Algebra F K] [IsScalarTower F K S] in
theorem w857491 {a : S} {c d : ℕ} (p : a ∈ Ψ c d) (n : ℕ) : a ^ n ∈ Ψ (n * c) (n * d) := by
  induction n with
  | zero => simpa using one
  | succ n ih =>
    rw [_root_.pow_succ, add_one_mul, add_one_mul]
    exact mul _ _ _ _ (mul_mem_mul ih p)
variable [Fintype σ] {ξ : σ → S} {x : ι → K}
theorem w719260 {q m lam W : ℕ} {X L : Fin q → K} {a : K} {G : Submodule F K} (o : 1 ∈ range x) (hx : ∀ i, algebraMap K S (x i) ∈ Ψ 0 1) (w763331 : ∀ i, L i ≠ 0)
    (st : ∀ i ρ c d e, (∀ v ∈ span F (range x) ^ (e + 2), ρ * algebraMap K S v ∈ Ψ c d ∧ ρ * (∏ i, ξ i) * algebraMap K S v ∈ Ψ c d) →
      ∀ v ∈ span F (range x) ^ e, ρ * algebraMap K S (L i * X i ^ 2 * v) ∈ Ψ (c + 1) d) (hg : ∀ i, ∀ f ∈ G, X i / L i ^ m * f ∈ span F (range x))
    (w511153 : ∀ c, ∃ e, span F (range x) ^ (c + e) ≤ span F (range (X ^ c)) * span F (range x) ^ e) (w959335 : ∀ B ≤ W, algebraMap K S a * (∏ i, ξ i) ^ B ∈ Ψ (lam * W) 0) :
    ∃ d, ∀ J, ∀ g ∈ G ^ (W * J), algebraMap K S (a ^ (m * J) * g) ∈ Ψ ((lam + 1) * m * W * J) d := by
  rcases W.eq_zero_or_pos with rfl | w492572
  · refine ⟨0, fun J g h => ?_⟩
    rw [zero_mul, _root_.pow_zero] at h
    obtain ⟨t, rfl⟩ := mem_one.1 h
    rw [mul_comm (a ^ _), map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, map_pow]
    simpa using smul_mem _ t (w857491 one mul (w959335 0 le_rfl) (m * J))
  have o' : 1 ∈ span F (range x) := subset_span o
  have z : ∀ c, span F (range x) ^ c ≤ (Ψ 0 c).comap (IsScalarTower.toAlgHom F K S).toLinearMap := fun c => by
    induction c with
    | zero => rw [_root_.pow_zero]; exact one_le.2 (show algebraMap K S 1 ∈ Ψ 0 0 by rw [map_one]; exact one)
    | succ c ih =>
      rw [_root_.pow_succ]
      refine mul_le.2 fun u hu v w573381 => ?_
      have a2 : algebraMap K S v ∈ Ψ 0 1 := (span_le (p := (Ψ 0 1).comap (IsScalarTower.toAlgHom F K S).toLinearMap)).2 (Set.range_subset_iff.2 hx) w573381
      change algebraMap K S (u * v) ∈ Ψ (0 + 0) (c + 1)
      rw [map_mul]
      exact mul 0 c 0 1 (mul_mem_mul (ih hu) a2)
  generalize span F (range x) = V at *
  generalize ∏ i, ξ i = Ξ at *
  have it : ∀ i d e n ρ c, (∀ B ≤ n, ∀ v ∈ V ^ (e + 2 * n), ρ * Ξ ^ B * algebraMap K S v ∈ Ψ c d) → ∀ v ∈ V ^ e, ρ * algebraMap K S ((L i * X i ^ 2) ^ n * v) ∈ Ψ (c + n) d := fun i d e n => by
    induction n with
    | zero => exact fun ρ c h v m => by simpa using h 0 le_rfl v m
    | succ n ih =>
      intro ρ c h v m
      have := ih (ρ * algebraMap K S (L i * X i ^ 2)) (c + 1) (fun B p u r => by
        rw [mul_right_comm ρ, mul_assoc, ← map_mul]
        exact st i _ c d _ (fun u r => ⟨h B (p.trans n.le_succ) u r, by rw [mul_assoc ρ, ← _root_.pow_succ]; exact h (B + 1) (Nat.succ_le_succ p) u r⟩) u r) v m
      rwa [mul_assoc, ← map_mul, ← mul_assoc, ← _root_.pow_succ', add_right_comm] at this
  have w683382 : ∀ d i (ρ : K) c e, (∀ v ∈ (V ^ W) ^ (e + 2), algebraMap K S (ρ * v) ∈ Ψ c d) → ∀ v ∈ (V ^ W) ^ e,
      algebraMap K S (ρ * a * L i ^ W * (X i ^ W) ^ 2 * v) ∈ Ψ (c + (lam * W + W)) d := fun d i ρ c e h v w573381 => by
    rw [← pow_mul] at h w573381
    have := it i d (W * e) W (algebraMap K S (ρ * a)) (c + lam * W) (fun B p u r => by
      have := mul _ _ _ _ (mul_mem_mul (h u (by rwa [mul_add, mul_comm W 2])) (w959335 B p))
      rwa [map_mul, mul_right_comm, ← mul_assoc, ← map_mul] at this) v w573381
    rwa [← map_mul, add_assoc, show ρ * a * ((L i * X i ^ 2) ^ W * v) = ρ * a * L i ^ W * (X i ^ W) ^ 2 * v by ring] at this
  have w321856 : ∀ T, ∃ N, (V ^ W) ^ (T + N) ≤ span F (range ((X ^ W) ^ T)) * (V ^ W) ^ N := fun T => (w511153 (W * T)).imp fun N p => by
    obtain ⟨N', hN⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left N w492572)
    rw [← pow_mul V, ← pow_mul V, ← pow_mul X, mul_add W, hN, ← add_assoc, pow_add V _ N', pow_add V N, ← mul_assoc]
    exact mul_le_mul' p le_rfl
  have hw : ∀ i, ∀ f ∈ G ^ W, X i ^ W / (L i ^ W) ^ m * f ∈ V ^ W := fun i f p => by
    have := w599509.w857491 (hg i) W f p
    rwa [div_pow, pow_right_comm] at this
  obtain ⟨N, w511153⟩ := w321856 (2 * (m * 1) + 1 + 0 * m)
  obtain ⟨d, h0⟩ : ∃ d, (V ^ W) ^ (2 * (m * 1) + 1 + 0 * m + N) ≤ (Ψ 0 d).comap (IsScalarTower.toAlgHom F K S).toLinearMap := ⟨_, (pow_mul V _ _).ge.trans (z _)⟩
  refine ⟨d, fun J g h => ?_⟩
  have := w599509.v537254 (fun c => (Ψ c d).comap (IsScalarTower.toAlgHom F K S).toLinearMap) (V := V ^ W) (G := G ^ W) (X := X ^ W) (E := fun _ => a)
    (L := L ^ W) (a := a) (p := 2) (q := lam * W + W) (m := m) (W := 1) (r := 0) (N := N) (w683382 d) (fun i => pow_ne_zero W (w763331 i)) hw
    (fun i => ⟨1, one_le.1 (_root_.pow_zero _).ge, by rw [_root_.pow_zero, pow_one]⟩) w511153 h0 J g (by rwa [one_mul, ← pow_mul]) 1
    (by simpa only [one_pow] using pow_mem_pow _ (pow_mem_pow V o' W) (2 * (m * 1) + 1 + 0 * m + N))
  rw [show (lam * W + W) * m * 1 * J = (lam + 1) * m * W * J by ring, mul_one] at this
  exact this
variable [Fintype β] [DecidableEq β] [DecidableEq σ] [Fintype κ] [DecidableEq κ] [Algebra k S] [CharZero k] [Algebra k F] [Algebra k K] [IsScalarTower k F K] [IsScalarTower k K S]
  {s : β → F} {y : κ → K} {D : κ → Derivation F K K} {Δ : β ⊕ σ ⊕ κ → Derivation k S S} (tb : IsTranscendenceBasis k s) (f : w387038 y D)
  (g : w387038 (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ y))) Δ) {Θ : K}
  (ext : ∀ (v : β ⊕ σ ⊕ κ → S) (P : MvPolynomial (β ⊕ σ ⊕ κ) k) g n r c c' d, w707046 Δ v ≠ 0 → 0 < n → r % n = 1 % n → ∀ γ ∈ P.support, g ^ n ∈ Ψ (n * c) (n * d) →
    g ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ γ i) * (w707046 Δ v / ∏ i, v i) / algebraMap K S Θ ∈ Ψ c' (r * d) → g * (w707046 Δ v / ∏ i, v i) / algebraMap K S Θ ∈ Ψ (c + 1) d)
include tb f g ext
theorem v791119 {V : Submodule F K} (hV : ∀ i, x i ∈ V) (o : 1 ∈ range x) (top : adjoin F (range x) = ⊤) {X l t : K} (w214124 : X ≠ 0) (hX : X ∈ V) (hl : X * l ∈ V) {w B : ℕ}
    (ht : algebraMap K S t ∈ Ψ w 0) (hε : X * (l * t) ∈ V) {h : κ → K} (hh : ∀ i, X * (l ^ B * h i) ∈ V ∧ X * (l ^ B / h i) ∈ V) (w847787 : w707046 D h ≠ 0) (ρ : S) (c d e : ℕ)
    (hρ : ∀ v ∈ V ^ (e + 2), ρ * algebraMap K S v ∈ Ψ c d ∧ ρ * (∏ i, ξ i) * algebraMap K S v ∈ Ψ c d) (v : K) (w573381 : v ∈ V ^ e) :
    ρ * algebraMap K S (l * t * (w707046 D h / ∏ i, h i) / Θ * X ^ 2 * v) ∈ Ψ (c + 1) d := by
  have := w684624 k F
  have w942729 : ∀ (t : F) {a c d}, a ∈ Ψ c d → algebraMap F S t * a ∈ Ψ c d := fun t a _ _ p => Algebra.smul_def t a ▸ smul_mem _ t p
  have w830936 : ∀ n : ℕ, ∀ v ∈ V ^ ((n + 1) * (e + 2)), (ρ * ∏ i, ξ i) ^ n * ρ * algebraMap K S v ∈ Ψ ((n + 1) * c) ((n + 1) * d) := fun n => by
    induction n with
    | zero => simpa using fun v m => (hρ v m).1
    | succ n ih =>
      intro v m
      rw [add_one_mul, pow_add] at m
      rw [add_one_mul _ c, add_one_mul _ d]
      refine Submodule.mul_induction_on m (fun a p b q => ?_) fun a b p q => by rw [map_add, mul_add]; exact add_mem p q
      rw [_root_.pow_succ, mul_right_comm _ _ ρ, map_mul, mul_mul_mul_comm]
      exact mul _ _ _ _ (mul_mem_mul (ih a p) (hρ b q).2)
  have he : ∀ j : Fin 1, X * (fun _ => l) j ∈ V := fun _ => hl
  have R : ∀ u, X * (l ^ B * u) ∈ V → u ∈ w492462 hX he := fun u p => ⟨1, fun _ => B, by simpa [mul_comm, mul_left_comm] using p⟩
  obtain ⟨p, hp, q, hq, e1⟩ := w972899 w214124 o top (w492462 hX he) (fun i => ⟨1, 0, by simpa [w214124] using hV i⟩) (w707046 D h / Θ)
  obtain ⟨P, P0, hP⟩ := w578716 (w398686 tb (w882322 f.tb w847787)) ((w492462 hX he).restrictScalars k) (by
    rintro (b | i)
    exacts [(w492462 hX he).algebraMap_mem _, R _ (hh i).1]) hp hq
  obtain ⟨γ, m⟩ := MvPolynomial.support_nonempty.2 P0
  rw [← e1] at hP
  obtain ⟨n, ν, hz⟩ := mul_mem (prod_mem fun i (_ : i ∈ Finset.univ) => pow_mem (R (h i)⁻¹ (div_eq_mul_inv (l ^ B) (h i) ▸ (hh i).2)) (γ (.inr i) + 1)) hP
  simp only [inv_pow, Finset.prod_inv_distrib, Fin.prod_univ_one] at hz
  obtain ⟨P', γ', m', w629055, w353047⟩ := w876644 s ξ h P γ m
  have w988070 : ∏ i, ξ i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => g.tb.1.ne_zero (.inr (.inl i))
  have s0 : algebraMap F S (∏ b, s b) ≠ 0 := (_root_.map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun i _ => tb.1.ne_zero i)
  convert ext _ P' (algebraMap F S (∏ b, s b) * (ρ * (∏ i, ξ i) * algebraMap K S (X * (l * t) * X * v))) 1 (ν 0 + n + 1) c ((ν 0 + n + 1) * c + (ν 0 + n + 1) * w) d
    ((w671916 tb f g h).trans_ne ((_root_.map_ne_zero _).2 w847787)) one_pos (Nat.mod_one _) γ' m' ?_ ?_ using 1
  · simp only [w671916 tb f g h, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, ← map_prod, map_div₀, map_mul, map_pow]
    field_simp
  · rw [pow_one, one_mul, one_mul]
    exact w942729 _ (hρ _ (by rw [add_comm, pow_add, sq]; exact mul_mem_mul (mul_mem_mul hε hX) w573381)).2
  · have a := mul_mem_mul (mul_mem_mul (mul_mem_mul hz (pow_mem_pow V hl (n + 1))) (pow_mem_pow V hX (2 * ν 0 + 1))) (pow_mem_pow _ w573381 (ν 0 + n + 1))
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, show n + (n + 1) + (2 * ν 0 + 1) + e * (ν 0 + n + 1) = (ν 0 + n + 1) * (e + 2) by ring, mul_assoc _ _ ((X * l) ^ _), mul_assoc _ _ (X ^ _),
      show l ^ ν 0 * X ^ n * (X * l) ^ (n + 1) * X ^ (2 * ν 0 + 1) = (l * X ^ 2) ^ (ν 0 + n + 1) by ring] at a
    have b := w942729 ((∏ b, s b) ^ (ν 0 + n + 1) / ∏ b, s b ^ (γ (.inl b) + 1)) (mul _ _ _ _ (mul_mem_mul (w830936 _ _ a) (w857491 one mul ht (ν 0 + n + 1))))
    simp only [_root_.pow_succ _ (γ' _), Finset.prod_mul_distrib] at w353047
    rw [div_mul_div_comm, w353047, w629055, w671916 tb f g h, map_mul, map_mul, map_mul, map_mul, w447470 w988070]
    simpa only [map_mul, map_div₀, map_pow, map_inv₀, mul_zero, add_zero] using b
theorem v044035 {τ τ' : Type} {b : τ → K} {u : τ' → K} {a : K} {m w lam W q : ℕ} {X : Fin q → K} (one' : 1 ∈ Ψ 1 0) (hx : ∀ i, algebraMap K S (x i) ∈ Ψ 0 1) (w774703 : Θ ≠ 0) (o : 1 ∈ range x)
    (top : adjoin F (range x) = ⊤) {A : Fin q → Set K} (hA : ∀ i, A i = (· / X i) '' range x) (ch : ∀ i, X i ≠ 0 ∧ X i ∈ range x ∧ (range u ⊆ A i ∨ ∃ (ε l : K) (h : κ → K) (B : ℕ), w707046 D h ≠ 0 ∧ l ≠ 0 ∧ l ∈ A i ∧
      (ε = l ∨ ε = 1 ∧ l⁻¹ ∈ range b) ∧ (∀ j, l ^ B * h j ∈ A i ∧ l ^ B / h j ∈ A i) ∧ ∀ a ∈ insert 1 (range u), a / (ε * (w707046 D h / ∏ i, h i) / Θ) ^ m ∈ A i))
    (w511153 : ∀ c, ∃ e, span F (range x) ^ (c + e) ≤ span F (range (X ^ c)) * span F (range x) ^ e) (hb : ∀ i, algebraMap K S (b i) ∈ Ψ w 0)
    (w959335 : ∀ γ : σ → ℕ, (∀ i, γ i ≤ W) → algebraMap K S a * ∏ i, ξ i ^ γ i ∈ Ψ (lam * W) 0) :
    ∃ d, ∀ J, ∀ g ∈ span F (insert 1 (range u)) ^ (W * J), algebraMap K S (a ^ (m * J) * g) ∈ Ψ ((lam + 1) * m * W * J) d := by
  have := w684624 k F
  have : ∀ i, ∃ L ≠ (0 : K), (∀ ρ c d e, (∀ v ∈ span F (range x) ^ (e + 2), ρ * algebraMap K S v ∈ Ψ c d ∧ ρ * (∏ i, ξ i) * algebraMap K S v ∈ Ψ c d) →
      ∀ v ∈ span F (range x) ^ e, ρ * algebraMap K S (L * X i ^ 2 * v) ∈ Ψ (c + 1) d) ∧ ∀ a ∈ insert 1 (range u), X i * (a / L ^ m) ∈ span F (range x) := fun i => by
    obtain ⟨w214124, hX, r⟩ := ch i
    replace hX : X i ∈ span F (range x) := subset_span hX
    have w636913 : ∀ z ∈ A i, X i * z ∈ span F (range x) := by
      rw [hA]
      rintro _ ⟨z, p, rfl⟩
      rw [mul_div_cancel₀ _ w214124]
      exact subset_span p
    rcases r with r | ⟨ε, l, h, B, w847787, w702372, w222759, r, hh, hu⟩
    · refine ⟨1, one_ne_zero, fun ρ c d e p v m => ?_, ?_⟩
      · simpa only [mul_one, one_mul, add_zero] using mul _ _ _ _ (mul_mem_mul (p _ (by rw [add_comm, pow_add]; exact mul_mem_mul (pow_mem_pow _ hX 2) m)).1 one')
      · simp only [one_pow, div_one]
        rintro _ (rfl | p)
        · rwa [mul_one]
        · exact w636913 _ (r p)
    obtain ⟨t, w', rfl, t0, ht, hε⟩ : ∃ t w', ε = l * t ∧ t ≠ 0 ∧ algebraMap K S t ∈ Ψ w' 0 ∧ X i * ε ∈ span F (range x) := by
      rcases r with rfl | ⟨rfl, j, r⟩
      · exact ⟨1, 0, (mul_one _).symm, one_ne_zero, by rwa [map_one], w636913 _ w222759⟩
      · exact ⟨l⁻¹, w, (mul_inv_cancel₀ w702372).symm, inv_ne_zero w702372, r ▸ hb j, by rwa [mul_one]⟩
    exact ⟨_, div_ne_zero (mul_ne_zero (mul_ne_zero w702372 t0) (div_ne_zero w847787 (Finset.prod_ne_zero_iff.2 fun j _ => (w882322 f.tb w847787).1.ne_zero j))) w774703,
      v791119 one mul tb f g ext (fun j => subset_span (Set.mem_range_self j)) o top w214124 hX (w636913 _ w222759) ht hε (fun j => ⟨w636913 _ (hh j).1, w636913 _ (hh j).2⟩) w847787, fun a p => w636913 _ (hu a p)⟩
  choose L w763331 st hg using this
  refine w719260 one mul o hx w763331 st (fun i z p => (span_le (p := (span F (range x)).comap (LinearMap.mulLeft F (X i / L i ^ m)))).2 (fun a r => ?_) p) w511153
    fun B p => Finset.prod_pow Finset.univ B ξ ▸ w959335 (fun _ => B) fun _ => p
  change X i / L i ^ m * a ∈ span F (range x)
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact hg i a r
end w258468.w436639.C
