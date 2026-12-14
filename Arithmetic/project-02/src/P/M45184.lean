module

public import P.M76093

public section
namespace w439130.w250134.w618655
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.w966260.v542217 (w007973 pull v483322 w455595)

section degrees
variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K] {dep : L → ℕ} {ω : L → ℝ}

private theorem w579604 {g g' : ℝ} (h : g ≤ g') : w271546 p dep K ω g ≤ w271546 p dep K ω g' :=
  fun _ hQ => w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

private theorem w860551 {g : ℝ} (hg : 0 ≤ g) : (1 : v129527 K dep) ∈ w271546 p dep K ω g := by
  have h := w539713 (p := p) (ω := ω) (Submodule.zero_mem (w271546 p dep K ω 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  exact w579604 hg h

private theorem w169548 {H : Submodule K (v129527 K dep)} {g : ℝ} (hg : 0 ≤ g) {x : v129527 K dep}
    (hx : x ∈ H) : x ∈ H * w271546 p dep K ω g := by
  simpa using Submodule.mul_mem_mul hx (w860551 (p := p) (ω := ω) hg)

private theorem w057133 {H : Submodule K (v129527 K dep)} {g g' : ℝ} (h : g ≤ g') :
    H * w271546 p dep K ω g ≤ H * w271546 p dep K ω g' :=
  mul_le_mul' le_rfl (w579604 h)

private theorem w413573 {H : Submodule K (v129527 K dep)} {x y : v129527 K dep} {g g' : ℝ}
    (hx : x ∈ H * w271546 p dep K ω g) (hy : y ∈ w271546 p dep K ω g') :
    x * y ∈ H * w271546 p dep K ω (g + g') := by
  have h : H * w271546 p dep K ω g * w271546 p dep K ω g' ≤ H * w271546 p dep K ω (g + g') := by
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun _ ha _ hb => w294710 ha hb)
  exact h (Submodule.mul_mem_mul hx hy)

private theorem w923681 {c : ℝ} :
    ∀ {m : ℕ} {a : Fin m → v129527 K dep}, (∀ i, a i ∈ w271546 p dep K ω c) →
      ∏ i, a i ∈ w271546 p dep K ω (m * c)
  | 0, _, _ => by
    rw [Fin.prod_univ_zero, Nat.cast_zero, zero_mul]
    exact w860551 le_rfl
  | m + 1, a, ha => by
    rw [Fin.prod_univ_succ, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact w294710 (ha 0) (w923681 fun i => ha i.succ)

private theorem w207868 {H : Submodule K (v129527 K dep)} {c : ℝ} :
    ∀ {m : ℕ} {a b : Fin m → v129527 K dep},
      (∀ i, a i ∈ w271546 p dep K ω c ∧ b i ∈ w271546 p dep K ω c ∧ a i - b i ∈ H * w271546 p dep K ω c) →
        ∏ i, a i - ∏ i, b i ∈ H * w271546 p dep K ω (m * c)
  | 0, _, _, _ => by simp
  | m + 1, a, b, h => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Nat.cast_succ, add_mul, one_mul]
    have key : a 0 * ∏ i : Fin m, a i.succ - b 0 * ∏ i : Fin m, b i.succ =
        (a 0 - b 0) * ∏ i : Fin m, a i.succ +
          (∏ i : Fin m, a i.succ - ∏ i : Fin m, b i.succ) * b 0 := by ring
    rw [key]
    refine Submodule.add_mem _ ?_ ?_
    · rw [add_comm]
      exact w413573 (h 0).2.2 (w923681 fun i => (h i.succ).1)
    · exact w413573 (w207868 fun i => h i.succ) (h 0).2.1

end degrees

section w546284
variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K]

omit [Fact p.Prime] in
private theorem w087503 {S : Type} [CommRing S] [Algebra K S] (z : w300491 p L S) (l : L) :
    ev K (fun _ : L => 2) z ((w317477 p _ K l).coeff 0) = (z l).coeff 0 :=
  w695311 z ⟨(l, 0), two_pos⟩

omit [Fact p.Prime] in
private theorem w744804 (l : L) :
    w199037 p (fun _ : L => 2) K (X l) = (w317477 p (fun _ : L => 2) K l).coeff 0 ^ p := by
  simp [w199037]

private theorem w156885 (ω : L → ℝ) (l : L) {a : v174850 fun _ : L => 2}
    (ha : a ∈ ((w317477 p (fun _ : L => 2) K l).coeff 0 ^ p).support) : v957260 p ω a = ω l := by
  obtain ⟨v, w573381⟩ : ∃ v : v973332 (fun _ : L => 2), v = ⟨(l, 0), two_pos⟩ := ⟨_, rfl⟩
  have hu : (w317477 p (fun _ : L => 2) K l).coeff 0 = X v := by
    subst w573381
    rfl
  rw [hu, X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  unfold v957260
  rw [Finsupp.weight_single, nsmul_eq_mul]
  subst w573381
  simp only [w269440]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  field_simp
  ring

private theorem w786542 (ω : L → ℝ) (l : L) :
    w199037 p (fun _ : L => 2) K (X l) ∈ w271546 p _ K ω (ω l) := by
  rw [w744804]
  exact w606670.2 fun a ha => (w156885 ω l ha).le

private theorem w125452 {κ : Type} (r : w300491 p κ (v129527 K fun _ : L => 2)) (q : κ)
    {k : ℕ} (hk : 1 ≤ k) : (r q).coeff 0 ^ p ∈ w783971 p K 2 k r := by
  have hle : (w317477 p (fun _ : κ => 2) K q).coeff 0 ^ p ∈ w271546 p _ K 1 k :=
    w606670.2 fun a ha => (w156885 1 q ha).trans_le
      (by rw [Pi.one_apply]; exact_mod_cast hk)
  have w112245 : (w317477 p (fun _ : κ => 2) K q).coeff 0 ^ p ∈ w360719 p _ K 1 1 :=
    w910113.2 fun a ha => (w156885 1 q ha).ge
  refine Submodule.mem_map.2 ⟨_, Submodule.mem_inf.2 ⟨w112245, hle⟩, ?_⟩
  rw [AlgHom.toLinearMap_apply, map_pow, w087503]

private theorem w304678 {κ : Type} (r : w300491 p κ (v129527 K fun _ : L => 2)) {k k' : ℕ} (h : k ≤ k') :
    w783971 p K 2 k r ≤ w783971 p K 2 k' r :=
  Submodule.map_mono (inf_le_inf_left _ (w579604 (by exact_mod_cast h)))

variable [CharP K p]

private theorem w214016 (hCF : w856342) (F : MvPolynomial L ℤ) :
    w199037 p (fun _ : L => 2) K (map (Int.castRingHom K) F) ∈ w271546 p _ K 1 F.totalDegree := by
  obtain ⟨w795580, w640775, -⟩ := hCF p K L F
  have h := w539713 (w795580 F.totalDegree 1 1 le_rfl zero_le_one fun _ => le_rfl).1 p
  rw [← w640775]
  change (w418905 p K F).coeff 0 ^ p ∈ _
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  convert h using 1
  field_simp

end w546284

private theorem w865024 {G G' : ℕ → ℕ} (hL : w439130.V.w618655.Lift G G') (g : ℕ) :
    g * (g * (1 + g) + g + g + 1) + g + 1 ≤ G' g := by
  have w759487 : id ≤ G := fun b => (Nat.le_add_right b 2).trans
    ((Nat.le_self_pow (by omega) _).trans (hL.1.2 b))
  have w462571 : g + 1 ≤ (g + 2) ^ g :=
    (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left (by omega) g)
  calc g * (g * (1 + g) + g + g + 1) + g + 1 ≤ (g + 1) * (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ g * (g + 2) ^ 2 := Nat.mul_le_mul_right _ w462571
    _ = (g + 2) ^ (g + 2) := (pow_add _ _ _).symm
    _ ≤ G g := hL.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le w759487 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hL.2 g

section w767405
variable {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem w769083 {Q : Type} {dep : Q → ℕ} {H : Submodule K (v129527 K dep)}
    {a e k w879939 : ℕ} {w413139 w959335 w090496 U w766109 Y B : v129527 K dep}
    (w391614 : w413139 ∈ w271546 p dep K 1 1) (w629826 : w959335 ∈ w271546 p dep K 1 1) (hxu : w766109 ∈ w271546 p dep K 1 1)
    (w739702 : w090496 ∈ w271546 p dep K 1 w879939) (hY : Y ∈ w271546 p dep K 1 k) (hB : B ∈ w271546 p dep K 1 k)
    (h₀ : w413139 - w959335 * w090496 ∈ H) (h₁ : U - w766109 ^ a * w413139 ^ e ∈ H)
    (hK : w090496 ^ e * (Y - w766109 ^ a * B) ∈ H * w271546 p dep K 1 k) :
    w413139 ^ e * Y - U * B ∈ H * w271546 p dep K 1 (e * (1 + w879939) + a + k + 1) := by
  have hc : (0 : ℝ) ≤ 1 + w879939 := by positivity
  have hE : (e : ℝ) ≤ e * (1 + w879939) := by nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e),
    (Nat.cast_nonneg w879939 : (0 : ℝ) ≤ w879939)]
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have w462571 : w413139 ^ e - (w959335 * w090496) ^ e ∈ H * w271546 p dep K 1 (e * (1 + w879939)) := by
    have h := w207868 (m := e) (a := fun _ => w413139) (b := fun _ => w959335 * w090496) fun _ =>
      ⟨w579604 (by linarith [(Nat.cast_nonneg w879939 : (0 : ℝ) ≤ w879939)]) w391614, w294710 w629826 w739702,
        w169548 hc h₀⟩
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  have hdiff : Y - w766109 ^ a * B ∈ w271546 p dep K 1 (a + k) := by
    refine Submodule.sub_mem _ (w579604 (by linarith) hY) ?_
    simpa using w294710 (w539713 hxu a) hB
  have key : w413139 ^ e * Y - U * B = (w413139 ^ e - (w959335 * w090496) ^ e) * (Y - w766109 ^ a * B) +
      w090496 ^ e * (Y - w766109 ^ a * B) * w959335 ^ e - (U - w766109 ^ a * w413139 ^ e) * B := by ring
  rw [key]
  refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact w057133 (by linarith) (w413573 w462571 hdiff)
  · exact w057133 (by linarith) (w413573 hK (w539713 w629826 e))
  · exact w057133 (by linarith) (w413573 (w169548 le_rfl h₁) hB)

variable [CharP K p]

private theorem w496551 [Finite ι] (hCF : w856342) (w887421 : w455595 p K 2)
    {Q κ' : Type} [Finite Q] {ρ : κ → MvPolynomial ι ℤ} {f : ι → Q} (hf : Function.Injective f)
    {f' : κ → κ'} (hf' : Function.Injective f') (r' : w300491 p κ' (w007973 K 2 Q))
    (hr' : ∀ b, r' (f' b) = aeval (fun l => w317477 p _ K (f l)) (ρ b)) (k : ℕ) :
    (w175660 p K ρ k).map (pull p K 2 f).toLinearMap ≤ w783971 p K 2 k r' * w271546 p _ K 1 k := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite Q
  rw [w175660, Submodule.map_mul]
  refine mul_le_mul' ((w887421 f hf).2.2.2.2 f' _ r' k hf' fun b j hj => ?_)
    (Submodule.map_le_iff_le_comap.2 fun A hA => (w887421 f hf).1 1 k A hA)
  rw [WittVector.map_coeff, hr']
  exact (hCF p K ι (ρ b)).2.2 _ (fun l => w317477 p _ K (f l)) j hj

private theorem w522158 (hCF : w856342) {d : ℕ} {ρ : κ → MvPolynomial ι ℤ}
    {E : MvPolynomial ι ℤ} {u : ι} {a e : ℕ}
    (r' : w300491 p ((κ ⊕ Fin 2) × Fin d) (w007973 K 2 ((ι ⊕ Fin 3) × Fin d)))
    (hr' : ∀ q, r' q = aeval (fun l => w317477 p _ K (l, q.2)) (w627607 ρ E u a e q.1))
    (q : κ ⊕ Fin 2) (i : Fin d) :
    (r' (q, i)).coeff 0 ^ p =
      w199037 p _ K (map (Int.castRingHom K) (rename (fun l => (l, i)) (w627607 ρ E u a e q))) := by
  rw [hr', show (fun l => w317477 p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (l, i)) =
    w317477 p _ K ∘ fun l => (l, i) from rfl, ← aeval_rename]
  exact (hCF p K _ _).2.1

private theorem w805958 [Finite ι] (hCF : w856342) (w887421 : w455595 p K 2) {d : ℕ}
    {ρ : κ → MvPolynomial ι ℤ} {E : MvPolynomial ι ℤ} {u : ι} {a e k k' : ℕ}
    (r' : w300491 p ((κ ⊕ Fin 2) × Fin d) (w007973 K 2 ((ι ⊕ Fin 3) × Fin d)))
    (hr' : ∀ q, r' q = aeval (fun l => w317477 p _ K (l, q.2)) (w627607 ρ E u a e q.1))
    (hk : k + 1 ≤ k') (i : Fin d) {Y B : w007973 K 2 ι}
    (hY : Y ∈ w271546 p _ K 1 k) (hB : B ∈ w271546 p _ K 1 k)
    (hK : w899055 p K E ^ e * (Y - w899055 p K (X u) ^ a * B) ∈ w175660 p K ρ k) :
    w199037 p _ K (X (.inr 1, i)) ^ e * pull p K 2 (fun l => (.inl l, i)) Y -
            w199037 p _ K (X (.inr 2, i)) * pull p K 2 (fun l => (.inl l, i)) B ∈
      w783971 p K 2 k' r' * w271546 p _ K 1 (e * (1 + E.totalDegree) + a + k + 1) := by
  have := Fintype.ofFinite ι
  set f : ι → (ι ⊕ Fin 3) × Fin d := fun l => (.inl l, i) with w059655
  have hf : Function.Injective f := fun l l' h => Sum.inl_injective (congrArg Prod.fst h)
  have hP := w887421 f hf
  have w739702 : pull p K 2 f (w199037 p _ K (map (Int.castRingHom K) E)) =
      w199037 p _ K (map (Int.castRingHom K) (rename (fun l => (l, i)) (rename Sum.inl E))) := by
    rw [hP.2.2.2.1, rename_rename, map_rename]
    rfl
  have hxu : pull p K 2 f (w199037 p _ K (X u)) = w199037 p _ K (X (.inl u, i)) := by
    rw [hP.2.2.2.1, rename_X]
  have w313712 : ∀ l, w199037 p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (X l) ∈ w271546 p _ K 1 1 :=
    fun l => w786542 1 l
  have w578897 : 1 ≤ k' := by omega
  rw [(hCF p K ι E).2.1, (hCF p K ι (X u)).2.1, map_X] at hK
  refine w769083 (w313712 _) (w313712 (.inr 0, i)) (hxu ▸ w313712 _)
    (hP.1 1 _ _ (w214016 hCF E)) (hP.1 1 _ _ hY) (hP.1 1 _ _ hB) ?_ ?_ ?_
  · rw [w739702]
    convert w125452 r' (.inr 0, i) w578897 using 1
    rw [w522158 hCF r' hr']
    simp [w627607]
  · rw [hxu]
    convert w125452 r' (.inr 1, i) w578897 using 1
    rw [w522158 hCF r' hr']
    simp [w627607]
  · have h := w496551 hCF w887421 hf (f' := fun b => (.inl b, i))
      (fun b b' h => Sum.inl_injective (congrArg Prod.fst h)) r'
      (fun b => by rw [hr']; exact aeval_rename _ _ _) k (Submodule.mem_map_of_mem hK)
    simp only [AlgHom.toLinearMap_apply, map_mul, map_pow, map_sub] at h
    exact mul_le_mul' (w304678 r' (by omega)) le_rfl h

end w767405

section product
variable {ι κ : Type} [Finite ι] {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem w227321 (hCF : w856342) (w887421 : w455595 p K 2) {d : ℕ}
    {ρ : κ → MvPolynomial ι ℤ} {E : MvPolynomial ι ℤ} {u : ι} {a e k k' : ℕ}
    (r' : w300491 p ((κ ⊕ Fin 2) × Fin d) (w007973 K 2 ((ι ⊕ Fin 3) × Fin d)))
    (hr' : ∀ q, r' q = aeval (fun l => w317477 p _ K (l, q.2)) (w627607 ρ E u a e q.1))
    (hk' : d * (e * (1 + E.totalDegree) + a + k + 1) + k + 1 ≤ k')
    (τ : ι ⊕ Fin 3 → ℝ) (γ' γ₀ : ℝ) (Y B : Fin d → w007973 K 2 ι)
    (w881476 : ∀ i, Y i ∈ w271546 p _ K (τ ∘ .inl) γ' ∧ Y i ∈ w271546 p _ K 1 k ∧ B i ∈ w271546 p _ K 1 k ∧
      w899055 p K E ^ e * (Y i - w899055 p K (X u) ^ a * B i) ∈ w175660 p K ρ k)
    (hγ : d * (γ' + e * τ (.inr 1)) ≤ γ₀) :
    ∏ i, w199037 p _ K (X (.inr 1, i)) ^ e * pull p K 2 (fun l => (.inl l, i)) (Y i) ∈
      w271546 p _ K 1 k' ⊓ w271546 p _ K (fun q : (ι ⊕ Fin 3) × Fin d => τ q.1) γ₀ ⊓
        (Submodule.span K {(∏ i, w199037 p _ K (X (.inr 2, i))) ^ 1} ⊔ w783971 p K 2 k' r') *
          w271546 p _ K 1 k' := by
  have := Fintype.ofFinite ι
  set f : Fin d → ι → (ι ⊕ Fin 3) × Fin d := fun i l => (.inl l, i) with w059655
  have hf : ∀ i, Function.Injective (f i) :=
    fun i l l' h => Sum.inl_injective (congrArg Prod.fst h)
  set c : ℝ := e * (1 + E.totalDegree) + a + k + 1 with hc
  have hk'' : (d : ℝ) * c + k + 1 ≤ k' := by
    have h := (Nat.cast_le (α := ℝ)).2 hk'
    push_cast at h
    linarith
  have he1 : (e : ℝ) ≤ e * (1 + E.totalDegree) := by
    nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e),
      (Nat.cast_nonneg E.totalDegree : (0 : ℝ) ≤ E.totalDegree)]
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w313712 : ∀ l, w199037 p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (X l) ∈ w271546 p _ K 1 1 :=
    fun l => w786542 1 l
  have hY' : ∀ i, pull p K 2 (f i) (Y i) ∈ w271546 p _ K 1 k :=
    fun i => (w887421 _ (hf i)).1 1 _ _ (w881476 i).2.1
  have hB' : ∀ i, pull p K 2 (f i) (B i) ∈ w271546 p _ K 1 k :=
    fun i => (w887421 _ (hf i)).1 1 _ _ (w881476 i).2.2.1
  have hA : ∀ i, w199037 p _ K (X (.inr 1, i)) ^ e * pull p K 2 (f i) (Y i) ∈ w271546 p _ K 1 c :=
    fun i => w579604 (g := e + k) (by linarith)
      (by simpa using w294710 (w539713 (w313712 (.inr 1, i)) e) (hY' i))
  have w287275 : ∀ i, w199037 p _ K (X (.inr 2, i)) * pull p K 2 (f i) (B i) ∈ w271546 p _ K 1 c :=
    fun i => w579604 (by linarith) (w294710 (w313712 _) (hB' i))
  have hdiff := w207868 (H := w783971 p K 2 k' r') fun i => ⟨hA i, w287275 i,
    w805958 hCF w887421 r' hr' (by omega) i (w881476 i).2.1 (w881476 i).2.2.1 (w881476 i).2.2.2⟩
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact w579604 (by nlinarith) (w923681 hA)
  · have w475834 : ∀ i, (fun q : (ι ⊕ Fin 3) × Fin d => τ q.1) ∘ f i = τ ∘ Sum.inl := fun _ => rfl
    have h := w923681 (c := e * τ (.inr 1) + γ') fun i =>
      w294710 (w539713 (w786542 (fun q : (ι ⊕ Fin 3) × Fin d => τ q.1) (.inr 1, i)) e)
        ((w887421 _ (hf i)).1 (fun q => τ q.1) _ _ ((w475834 i).symm ▸ (w881476 i).1))
    exact w579604 (by linarith) h
  · have h₁ : ∏ i, w199037 p _ K (X (.inr 2, i)) * pull p K 2 (f i) (B i) ∈
        (Submodule.span K {(∏ i, w199037 p _ K (X (.inr 2, i))) ^ 1} ⊔ w783971 p K 2 k' r') *
          w271546 p _ K 1 k' := by
      rw [Finset.prod_mul_distrib]
      have hle : Submodule.span K {(∏ i, w199037 p _ K (X (.inr 2, i))) ^ 1} *
          w271546 p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K 1 (d * k) ≤
          (Submodule.span K {(∏ i, w199037 p _ K (X (.inr 2, i))) ^ 1} ⊔ w783971 p K 2 k' r') *
            w271546 p _ K 1 k' :=
        mul_le_mul' le_sup_left (w579604 (by nlinarith))
      exact hle (Submodule.mul_mem_mul (by rw [pow_one]; exact Submodule.mem_span_singleton_self _)
        (w923681 hB'))
    have h₂ := mul_le_mul' (le_sup_right (a := Submodule.span K
      {(∏ i, w199037 p _ K (X (.inr 2, i))) ^ 1})) (w579604 (g' := (k' : ℝ)) (by nlinarith)) hdiff
    convert Submodule.add_mem _ h₁ h₂ using 1
    ring

end product

theorem w174198 : w012601 := by
  intro hT hCF G G' hL ι κ _ _ ρ E u d a e k g hg hE k' hk' p _ K _ _ τ γ' γ Y B w881476 hγ
  have w887421 : w455595 p K 2 := (hT p K 2).2.2.2.1
  have hsize : d * (e * (1 + E.totalDegree) + a + k + 1) + k + 1 ≤ k' := by
    refine le_trans ?_ ((w865024 hL g).trans hk')
    gcongr <;> omega
  simp only [w439130.null, bot_sup_eq, sup_bot_eq, iInf_const]
  exact w227321 hCF w887421 _ (fun _ => rfl) hsize τ γ' (γ 0) Y B w881476 hγ

end w439130.w250134.w618655
