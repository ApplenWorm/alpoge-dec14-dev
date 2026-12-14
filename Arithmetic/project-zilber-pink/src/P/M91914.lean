import P.M13857

set_option autoImplicit false
noncomputable section
namespace w581521.H.w328453
open w810138.w250134 w581521.N
variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {n : ℕ}

def v174850 (j : K →+* L) (𝒪 : Set (ValuationSubring L)) (z : L) (c : ℕ) (ψ : K) : Prop :=
  ∀ O ∈ 𝒪, O.valuation (j ψ) = O.valuation z ^ c
structure w632472 (j : K →+* L) (𝒪 : Set (ValuationSubring L)) (z : L) (A N : ℕ) (a : K → ℕ) (t : Fin n → K) (Ψ : Finset K) : Prop where
  w617143 : ∀ O ∈ 𝒪, O.valuation z ≤ 1
  w966260 : ∀ O ∈ 𝒪, (N : L)⁻¹ ∈ O
  t1 : ∀ O ∈ 𝒪, ∀ i, O.valuation (j (t i)) ≤ O.valuation z ^ a (t i)
  le : ∀ ψ ∈ Ψ, a ψ ≤ A
  u1 : ∀ ψ ∈ Ψ, (∀ O ∈ 𝒪, O.valuation (j ψ) ≤ O.valuation z ^ a ψ) → v174850 j 𝒪 z (a ψ) ψ
  w780697 : ∀ ψ ∈ Ψ, ∀ c, v174850 j 𝒪 z c ψ → v174850 j 𝒪 z (a ψ) ψ
  w991243 : ∀ ψ ∈ Ψ, ∀ ψ' ∈ Ψ, ψ - ψ' ∈ Ψ → a ψ ≤ a ψ' → a ψ ≤ a (ψ - ψ')
  u4 : ∀ ψ ∈ Ψ, (∀ O ∈ 𝒪, O.valuation z = 1 → ∀ g ∈ w387077 O, (∀ i, g (j (t i)) = j (t i)) → g (j ψ) = j ψ) →
    (∀ O ∈ 𝒪, O.valuation z ^ A ≤ O.valuation (j ψ)) → v174850 j 𝒪 z (a ψ) ψ
def w565168 (x t : Fin n → K) (Ψ w306442 B : Finset K) : Prop := ∀ (L : Type) [Field L] (j : K →+* L) (ι : L ≃+* L),
  (∀ i, ι (j (t i)) = j (t i)) → ((∀ ψ ∈ Ψ, ι (j ψ) = j ψ) ∧ ∀ i, ι (j (x i)) = j (x i)) ∨
    ∃ ψ ∈ Ψ, ∃ ψ' ∈ w306442, ∃ b ∈ B, (ι (j ψ) - j ψ) * j b = j ψ'
structure w534253 (x : Fin n → K) (Ψ B : Finset K) (N : ℕ) (a : K → ℕ) (t : Fin n → K) : Prop where
  mem : ∀ i, t i ∈ Ψ
  int : ∀ O : ValuationSubring K, (∀ i, t i ∈ O) → (N : K)⁻¹ ∈ O → ∀ i, x i ∈ O
  w883369 : w565168 x t Ψ Ψ B
  ord : ∀ (L : Type) [Field L] [CharZero L] (j : K →+* L) 𝒪 z A, w632472 j 𝒪 z A N a t Ψ → ∀ ψ ∈ Ψ, v174850 j 𝒪 z (a ψ) ψ
def w463224 (x : Fin n → K) (Φ : Finset K) : Prop := ∃ (Ψ B : Finset K) (N : ℕ), Φ ⊆ Ψ ∧ 0 < N ∧ (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ ψ ∈ w455416 x) ∧
  (∀ b ∈ B, b ∈ w455416 x) ∧ ∀ a, ∃ t, w534253 x Ψ B N a t

variable {j : K →+* L} {𝒪 : Set (ValuationSubring L)} {z : L} {A N : ℕ} {a : K → ℕ} {t x : Fin n → K} {Ψ Φ B : Finset K}

omit [CharZero K] in
theorem w632472.mono (c : w632472 j 𝒪 z A N a t Ψ) {m N' : ℕ} {t' : Fin m → K} (w314287 : 0 < N) (d : N' ∣ N) (h : ∀ i, ∃ k, t' i = t k)
    (s : Φ ⊆ Ψ) : w632472 j 𝒪 z A N' a t' Φ :=
  ⟨c.w617143, fun O o => w581756 (c.w966260 O o) w314287 d, fun O o i => (h i).elim fun k e => e ▸ c.t1 O o k, fun ψ m => c.le ψ (s m),
    fun ψ m => c.u1 ψ (s m), fun ψ m => c.w780697 ψ (s m), fun ψ m ψ' m' k => c.w991243 ψ (s m) ψ' (s m') (s k),
    fun ψ m u => c.u4 ψ (s m) fun O o e g i f => u O o e g i fun k => (h k).elim fun l e => e ▸ f l⟩

variable [IsAlgClosed K]

omit [CharZero K] in
theorem w204339 (H : ∀ F, F ≠ 0 → w463224 x {w059768 x F}) (hΦ : ∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ w455416 x) : w463224 x Φ := by
  classical
  choose! s s1 s2 using fun φ (h : φ ∈ Φ) => conj (hΦ φ h).2
  obtain ⟨F, w042989, hF⟩ := w474009 (x := x) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ)) fun d h => by
    obtain h | h := Finset.mem_union.1 h
    · exact (hΦ d h).2
    obtain ⟨φ, m, h⟩ := Finset.mem_biUnion.1 h
    obtain ⟨r, h', rfl⟩ := Finset.mem_image.1 h
    exact sub_mem (s1 φ m r h') (hΦ φ m).2
  obtain ⟨Ψ, B, N, sub, w314287, hΨ, hB, H⟩ := H F w042989
  have mF := sub (Finset.mem_singleton_self _)
  have h1 : ∀ ψ ∈ Ψ ∪ Φ, ψ ≠ 0 ∧ ψ ∈ w455416 x := fun ψ h => (Finset.mem_union.1 h).elim (hΨ ψ) (hΦ ψ)
  have h2 : ∀ b ∈ B ∪ Finset.image (w059768 x F / ·) _, b ∈ w455416 x := fun b h =>
    (Finset.mem_union.1 h).elim (hB b) fun h => Finset.forall_mem_image.2 (fun d => hF d) b h
  refine ⟨_, _, N, Finset.subset_union_right, w314287, h1, h2, fun a => (H a).imp fun t w731930 => ?_⟩
  have sp : w565168 x t (Ψ ∪ Φ) Ψ (B ∪ Finset.image (w059768 x F / ·) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ))) := fun L _ j ι h => by
    obtain ⟨f1, f2⟩ | ⟨ψ, m, ψ', m', b, w841755, e⟩ := w731930.w883369 L j ι h
    · by_cases f : ∀ φ ∈ Φ, ι (j φ) = j φ
      · exact .inl ⟨fun ψ h => (Finset.mem_union.1 h).elim (f1 ψ) (f ψ), f2⟩
      obtain ⟨φ, m, ne⟩ : ∃ φ ∈ Φ, ι (j φ) ≠ j φ := by simpa using f
      obtain ⟨r, hr, e⟩ := s2 φ m L j ι f2
      refine .inr ⟨φ, Finset.mem_union_right _ m, _, mF, _, Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨φ, m, Finset.mem_image_of_mem _ hr⟩))), ?_⟩
      rw [map_div₀, map_sub, e, mul_div_cancel₀ _ (sub_ne_zero.2 ne)]
    · exact .inr ⟨ψ, Finset.mem_union_left _ m, ψ', m', b, Finset.mem_union_left _ w841755, e⟩
  refine ⟨fun i => Finset.mem_union_left _ (w731930.mem i), w731930.int, fun L _ j ι h => (sp L j ι h).imp_right
    fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, m, ψ', Finset.mem_union_left _ m', h⟩, fun L _ _ j 𝒪 z A c φ m => ?_⟩
  have M := w731930.ord L j 𝒪 z A (c.mono w314287 dvd_rfl (fun i => ⟨i, rfl⟩) Finset.subset_union_left)
  have az : ∀ O ∈ 𝒪, ∀ b ∈ w455416 x, j b ∈ O := fun O o b hb => w034976.1 hb (O.comap j) (w731930.int _ (fun k =>
    O.mem_of_valuation_le_one _ ((c.t1 O o k).trans (pow_le_one' (c.w617143 O o) _)))
      (show j _ ∈ O by rw [map_inv₀, map_natCast]; exact c.w966260 O o))
  refine (Finset.mem_union.1 m).elim (M φ) fun m' => c.u4 φ m (fun O o w617143 g w583643 fx => (sp L j g fx).elim (·.1 φ m)
    fun ⟨ψ, h, ψ', h', b, hb, e⟩ => absurd ?_ (w718029 (v759039 (az O o b (h2 b hb))) (w583643 _ (az O o ψ (h1 ψ h).2))).ne) fun O o => ?_
  · rw [← map_mul, mul_comm, e, M ψ' h' O o, w617143, one_pow]
  · refine (pow_le_pow_of_le_one zero_le (c.w617143 O o) (c.le _ (Finset.mem_union_left _ mF))).trans ((M _ mF O o).ge.trans ?_)
    rw [← mul_div_cancel₀ (w059768 x F) (hΦ φ m').1, map_mul, map_mul]
    exact mul_le_of_le_one_right' (v759039 (az O o _ (hF φ (Finset.mem_union_left _ m'))))

omit [IsAlgClosed K] in
theorem w938564 (x : Fin 0 → K) (F : MvPolynomial (Fin 0) ℤ) (w042989 : F ≠ 0) : w463224 x {w059768 x F} := by
  obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) F
  have c0 : c ≠ 0 := MvPolynomial.C_ne_zero.1 w042989
  rw [eq_intCast, map_intCast]
  refine ⟨_, ∅, _, subset_rfl, Int.natAbs_pos.2 c0, fun ψ h => Finset.mem_singleton.1 h ▸ ⟨Int.cast_ne_zero.2 c0,
    intCast_mem _ c⟩, by simp, fun a => ⟨x, (·.elim0), fun _ h _ => h, fun L _ j ι h => .inl ⟨by simp, h⟩,
      fun L _ _ j 𝒪 z A k ψ h => k.w780697 ψ h 0 fun O o => ?_⟩⟩
  rw [Finset.mem_singleton.1 h, map_intCast, pow_zero]
  exact w213143 (k.w966260 O o) (Int.natAbs_pos.2 c0) (Int.dvd_natAbs.2 dvd_rfl)

omit [CharZero K] [IsAlgClosed K] [CharZero L] in
theorem w047133 (S : Multiset K) (h : ∀ q ∈ S, v174850 j 𝒪 z (a q) q) : v174850 j 𝒪 z (S.map a).sum S.prod := fun O o => by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons q S ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, map_mul, map_mul, pow_add,
      h q (Multiset.mem_cons_self _ _) O o, ih fun q m => h q (Multiset.mem_cons_of_mem m)]
omit [CharZero K] [IsAlgClosed K] [Field K] in
theorem w222876 (p : K) (t : Fin n → K) : ∃ T : Fin (n + 1) → K, T ∘ Fin.succ = t ∧
    ∀ q : K → Prop, (∀ i, q (T i)) ↔ q p ∧ ∀ i, q (t i) := ⟨Fin.cons p t, rfl, fun _ => Fin.forall_fin_succ⟩
omit [CharZero K] [IsAlgClosed K] in
theorem v526961 {S : Subring K} {p q : K} (h : p - q ∈ S) : p ∈ S ↔ q ∈ S :=
  ⟨fun m => sub_sub_cancel p q ▸ sub_mem m h, fun m => sub_add_cancel p q ▸ add_mem h m⟩

theorem w789401 (sh : w113473) (ih : ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x → (∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ w455416 x) → w463224 x Φ)
    {x : Fin (n + 1) → K} (hx : AlgebraicIndependent ℚ x) (F : MvPolynomial (Fin (n + 1)) ℤ) (w042989 : F ≠ 0) : w463224 x {w059768 x F} := by
  classical
  obtain ⟨x', P, y, N, S, μ, ν, k, w314287, a1, a2, a3, hP, hA, hS, d1, d2, e⟩ := v319415 sh hx w042989
  have az : ∀ b ∈ w455416 x', b ∈ w455416 x := fun b h => w034976.2 fun O o => w034976.1 h O fun i => w034976.1 (a1 i) O o
  have w674330 : AlgebraicIndependent ℚ x' := by
    obtain ⟨T, rfl, h⟩ := w222876 y x'
    obtain ⟨b, c⟩ := (h (· ∈ w377109 T)).1 (w113124 T)
    exact (w782945 hx (hA (w377109 T) c b (by simpa using w058158 T (N : ℚ)⁻¹))).comp _ (Fin.succ_injective n)
  obtain ⟨Ψ, B, N', sub, w018519, hΨ, hB, H⟩ := ih x' ((Finset.image₂ (· - ·) P P).erase 0) w674330
    fun d h => ⟨Finset.ne_of_mem_erase h, by
      obtain ⟨p, m, q, m', e⟩ := Finset.mem_image₂.1 (Finset.mem_of_mem_erase h)
      rw [← e, ← sub_sub_sub_cancel_right p q y]
      exact sub_mem (hP p m).2 (hP q m').2⟩
  have w309973 : ∀ p ∈ P, ∀ q ∈ P, p = q ∨ p - q ∈ Ψ := fun p m q m' => (eq_or_ne p q).imp_right fun ne =>
    sub (Finset.mem_erase.2 ⟨sub_ne_zero.2 ne, Finset.mem_image₂_of_mem m m'⟩)
  obtain ⟨Ω, cs⟩ : ∃ Ω : Finset K, ∀ p : K → Prop, (∀ ψ ∈ Ω, p ψ) ↔ p (w059768 x F) ∧ (∀ ψ ∈ P, p ψ) ∧ ∀ ψ ∈ Ψ, p ψ :=
    ⟨insert (w059768 x F) (P ∪ Ψ), fun p => by rw [Finset.forall_mem_insert, Finset.forall_mem_union]⟩
  obtain ⟨s0, s1, s2⟩ := (cs (· ∈ Ω)).1 fun _ => id
  have w768082 := mul_pos w314287 w018519
  refine ⟨Ω, B, _, Finset.singleton_subset_iff.2 s0, w768082, (cs _).2 ⟨⟨(w042532 hx).v164908 w042989, w713358 _ (w237514 x) F⟩,
    fun p m => (hP p m).imp_right fun h => (v526961 (az _ h)).2 a2, fun ψ m => (hΨ ψ m).imp_right (az ψ)⟩,
    fun b h => az b (hB b h), fun a => ?_⟩
  obtain ⟨t, w731930⟩ := H a
  obtain ⟨p, mp, w382937⟩ := P.exists_max_image a ⟨y, a3⟩
  obtain ⟨T, T1, hT⟩ := w222876 p t
  refine ⟨T, (hT (· ∈ Ω)).2 ⟨s1 p mp, fun i => s2 _ (w731930.mem i)⟩, fun O o h => ?_, fun L _ j ι h => ?_, fun L _ _ j 𝒪 z A c => ?_⟩
  · obtain ⟨o, o'⟩ := (hT (· ∈ O)).1 o
    have := w731930.int O o' (w581756 h w768082 (dvd_mul_left _ _))
    exact hA O.toSubring this ((v526961 (S := O.toSubring) (w034976.1 (hP p mp).2 O this)).1 o)
      (w581756 (A := O) h w768082 (dvd_mul_right _ _))
  · obtain ⟨h, h'⟩ := (hT fun b => ι (j b) = j b).1 h
    refine (w731930.w883369 L j ι h').imp (fun ⟨f1, f2⟩ => ?_) fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, s2 _ m, ψ', s2 _ m', h⟩
    have w207706 : ∀ q ∈ P, ι (j q) = j q := fun q m => (w309973 q m p mp).elim (fun e => by rw [e, h]) fun d =>
      (v526961 (S := ((ι : L →+* L).comp j).eqLocus j) (f1 _ d)).2 h
    have w816711 := hA (((ι : L →+* L).comp j).eqLocus j) f2 (w207706 y a3) (show ι (j _) = j _ by simp)
    exact ⟨(cs fun ψ => ι (j ψ) = j ψ).2 ⟨w713358 _ w816711 F, w207706, f1⟩, w816711⟩
  have M := w731930.ord L j 𝒪 z A (c.mono w768082 (dvd_mul_left _ _) (fun i => ⟨i.succ, (congrFun T1 i).symm⟩) s2)
  have w666651 : ∀ q ∈ P, v174850 j 𝒪 z (a q) q := fun q m => c.u1 q (s1 q m) fun O o => by
    have l := ((hT fun b => O.valuation (j b) ≤ O.valuation z ^ a b).1 (c.t1 O o)).1.trans
      (pow_le_pow_of_le_one zero_le (c.w617143 O o) (w382937 q m))
    obtain e | d := w309973 q m p mp
    · rwa [← e] at l
    have := O.valuation.map_add_le ((M _ d O o).trans_le (pow_le_pow_of_le_one zero_le (c.w617143 O o)
      (c.w991243 q (s1 q m) p (s1 p mp) (s2 _ d) (w382937 q m)))) l
    rwa [← map_add, sub_add_cancel] at this
  refine (cs fun ψ => v174850 j 𝒪 z (a ψ) ψ).2 ⟨c.w780697 _ s0 (S.map a).sum fun O o => ?_, w666651, M⟩
  have h := w581756 (c.w966260 O o) w768082 (dvd_mul_right _ _)
  have := congrArg (fun b => O.valuation (j b)) e
  simp only [map_mul, map_pow, map_intCast, w213143 h w314287 d1, w213143 h w314287 d2, one_pow, one_mul] at this
  exact this.trans (w047133 S (fun q m => w666651 q (hS q m)) O o)

theorem w097175 (sh : w113473) (n : ℕ) : ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x →
    (∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ w455416 x) → w463224 x Φ := by
  induction n with
  | zero => exact fun x _ _ => w204339 (w938564 x)
  | succ n ih => exact fun _ _ h => w204339 (w789401 sh ih h)

end w581521.H.w328453
