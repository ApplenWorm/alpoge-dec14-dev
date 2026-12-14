module
public import P.M11172

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w615998
open MvPolynomial w439130.V.w618655

private theorem w903527 {g : ℕ} {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {P : MvPolynomial σ ℤ}
    (h : v992012 g P) : v992012 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using h.2

private theorem w721313 {g : ℕ} {σ : Type} (i : σ) (hg : 1 ≤ g) : v992012 g (X i : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X]; exact hg, by rw [support_X]; simp [Nat.one_le_two_pow]⟩

private theorem w002415 {g : ℕ} {σ : Type} : v992012 g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp [Nat.one_le_two_pow]⟩

private theorem w958804 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w331226 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by omega : b < b + 2) ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem w016201 {G : ℕ → ℕ} (hG : w767388 G) : ∀ n b, n + b ≤ G^[n] b
  | 0, b => by simp
  | n + 1, b => by
    rw [Function.iterate_succ_apply]
    have := w016201 hG n (G b)
    have := w331226 hG b
    omega

private theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {n m : ℕ} (h : n ≤ m) (b : ℕ) : G^[n] b ≤ G^[m] b :=
  Function.monotone_iterate_of_id_le (fun x => (w331226 hG x).le) h b

private theorem w967015 {G G' : ℕ → ℕ} (w513829 : v383889 1 G G') {n : ℕ} (hn : n ≤ 99) (b : ℕ) :
    G^[n] b ≤ G' b := by
  have h := w513829.2 b
  rw [Function.iterate_one] at h
  refine le_trans (w496146 w513829.1 ?_ b) h
  have := w016201 w513829.1 99 b
  omega

private theorem w044269 {γ k K : Type} [Field k] [Field K] [Algebra k K] {c : γ → k} {r : ℕ}
    (x : Fin (r + 1) → K) (q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ) :
    aeval x (aeval (Sum.elim (fun j => C (c j)) X) q) = aeval (Sum.elim (fun j => algebraMap k K (c j)) x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

variable {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.w126505 o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem w968506 {τ R : Type} [CommRing R] {y : τ → R} {x : R} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, w958804 h hb, he⟩

def w228390 (hΦ : Φ.w534570 g c U T) : w198150 where
  K := K
  τ := U ⊕ T
  y := w970900 c U ξ T
  indep := hΦ.2.2.2.2.1

theorem w319448 (hΦ : Φ.w534570 g c U T) (j : γ) :
    w854558 g (w970900 c U ξ T) (algebraMap k K (c j)) := by
  obtain ⟨H, h0, hb, he⟩ := hΦ.2.2.2.2.2.1 j
  have hf : Function.Injective (Option.map (Sum.inl : U → U ⊕ T)) := Option.map_injective Sum.inl_injective
  refine ⟨rename (Option.map Sum.inl) H, fun h => h0 (rename_injective _ hf (by simpa using h)),
    w903527 hf hb, ?_⟩
  have hc : (fun o : Option (U ⊕ T) => o.elim (algebraMap k K (c j)) (w970900 c U ξ T)) ∘ Option.map Sum.inl =
      algebraMap k K ∘ fun o : Option U => o.elim (c j) fun j : U => c j := by
    funext o; cases o <;> rfl
  rw [aeval_rename, hc, aeval_algebraMap_apply, he, map_zero]

theorem w064642 {G : ℕ → ℕ} (hT : v483322 G) (hΦ : Φ.w534570 g c U T) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (l : Fin (r + 1)) : w854558 (G g) (w970900 c U ξ T) (ξ l / ξ b) := by
  have hg : 1 ≤ g := by have := hΦ.2.1; omega
  have hq : w913216 g ξ (ξ l / ξ b) :=
    ⟨X l, X b, w721313 l hg, w721313 b hg, by rw [aeval_X]; exact hb, by rw [aeval_X, aeval_X, mul_div_cancel₀ _ hb]⟩
  exact (hT.1.2.1 (w228390 hΦ) g (Fin (r + 1))).1 ξ (ξ l / ξ b) (fun l => (hΦ.2.2.2.2.2.2 l).1) hq

theorem w722959 {G : ℕ → ℕ} (hT : v483322 G) (hG : w767388 G) (hΦ : Φ.w534570 g c U T) {b : Fin (r + 1)}
    (hb : ξ b ≠ 0) {p : MvPolynomial (Fin (r + 1)) k} (hp : w470579 g c p) :
    w854558 (G (G g)) (w970900 c U ξ T) (aeval (fun l => ξ l / ξ b) p) := by
  obtain ⟨q, hq, rfl⟩ := hp
  have hle : g ≤ G g := (w331226 hG g).le
  rw [w044269]
  set w : γ ⊕ Fin (r + 1) → K := Sum.elim (fun j => algebraMap k K (c j)) fun l => ξ l / ξ b
  have hw : w913216 (G g) w (aeval w q) :=
    ⟨q, 1, w958804 hle hq, w002415, by rw [map_one]; exact one_ne_zero, by rw [map_one, one_mul]⟩
  refine (hT.1.2.1 (w228390 hΦ) (G g) (γ ⊕ Fin (r + 1))).1 w _ ?_ hw
  rintro (j | l)
  · exact w968506 hle (w319448 hΦ j)
  · exact w064642 hT hΦ hb l

theorem w582231 {G G' : ℕ → ℕ} (w513829 : v383889 1 G G') (g : ℕ) : G (G g) ≤ G' g :=
  w967015 w513829 (n := 2) (by omega) g

theorem w324033 {G G' G'' : ℕ → ℕ} (w513829 : v383889 1 G G') (hJ' : v383889 1 G' G'') (g : ℕ) :
    G'^[9] g ≤ G'' g ∧ G (G'^[9] g) ≤ G'' g := by
  refine ⟨w967015 hJ' (by omega) g, le_trans ?_ (w967015 hJ' (n := 10) (by omega) g)⟩
  rw [Function.iterate_succ_apply']
  exact (w967015 w513829 (n := 1) (by omega) _)

end w615998
end w387988.w430892
