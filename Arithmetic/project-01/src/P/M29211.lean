import P.M62736
import P.M76262

noncomputable section
namespace w439130.w078010.w044297
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w906888
open w439130.V.v748001 (w714333)
open w357961.w080701 (w702044)

namespace v999155
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : v999155 p α β κ)

private theorem w561226 (F : w007973 (w702044 p) D.n α) : D.w091450 (pull p (w702044 p) D.n .inl F) = D.w799342 F := by
  have h1 : pull p (w702044 p) D.n (Sum.inl : α → α ⊕ β) F =
      ev (w702044 p) _ (fun s => w317477 p (fun _ : α ⊕ β => D.n) (w702044 p) (Sum.inl s)) F := rfl
  rw [w091450, w799342, h1, w439130.w966260.w279396.w084816]
  simp only [w439130.V.v801307.w468141.w634049]
  rfl

private theorem w341184 (l : β) :
    WittVector.map (pull p (w702044 p) D.n (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool)).toRingHom
      (rel p (w702044 p) D.n D.den D.num l) = D.v919740 (some (.inl l)) := by
  simp only [rel, v919740, w902689, w092630, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub, map_mul,
    w439130.V.v801307.w468141.w003238, w439130.V.v801307.w468141.w634049, eval₂_sub,
    eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def]

theorem transfer {b e : ℕ} (hb : 1 ≤ b) (w051119 : 2 * b ≤ D.k') (he : e * D.N ≤ b) {A : w007973 (w702044 p) D.n (α ⊕ β)}
    {Q : w007973 (w702044 p) D.n α} (hA : A ∈ w271546 p _ (w702044 p) 1 b) (hQ : Q ∈ w271546 p _ (w702044 p) 1 b)
    (h : algebraMap _ D.Field D.w691975 ^ e * D.w032541 A = algebraMap _ D.Field Q) :
    D.w799342 D.w691975 ^ (e + D.n * (2 * b - 1)) * D.w091450 (D.T A) -
      D.w799342 D.w691975 ^ (D.n * (2 * b)) * D.w799342 Q ∈
        D.w175660 * w271546 p _ (w702044 p) 1 (2 * b + D.n * D.N * (2 * b) : ℕ) := by
  obtain ⟨w187344, hpd⟩ : ∃ w187344, pull p (w702044 p) D.n (Sum.inl : α → α ⊕ β) D.w691975 = w187344 := ⟨_, rfl⟩
  have w600512 : w445050 p (w702044 p) D.n (β := β) D.den = w187344 := D.w967646.symm.trans hpd
  obtain ⟨A', hA'⟩ : ∃ A', A' = w187344 ^ e * A - pull p (w702044 p) D.n (Sum.inl : α → α ⊕ β) Q := ⟨_, rfl⟩
  have w247319 : ev (w702044 p) _ D.v779970 A' = 0 := by
    change D.w032541 A' = 0
    rw [hA', map_sub, map_mul, map_pow, ← hpd, D.w927745, D.w927745, h, sub_self]
  have w307406 : w138053 p (w702044 p) D.n D.den D.num A' :=
    D.w630204 p (w702044 p) α β D.Field D.n D.den D.num D.v779970 A' D.w054410 D.w210468 D.w431497
      D.w631326 w247319
  have w828552 := D.w572395 (Sum.inl : α → α ⊕ β) Sum.inl_injective
  have w387424 : pull p (w702044 p) D.n (Sum.inl : α → α ⊕ β) Q ∈ w271546 p _ (w702044 p) 1 b :=
    w828552.1 1 b Q (by rw [Pi.one_comp]; exact hQ)
  have w462571 : w187344 ^ e ∈ w271546 p _ (w702044 p) 1 (e * D.N : ℕ) := by
    have := w539713 (w439130.V.v801307.w338814.w974630 (β := β) D.w054410 D.w827875) e
    rw [w600512] at this
    simpa [Nat.cast_mul] using this
  have w064461 : A' ∈ w271546 p _ (w702044 p) 1 ((2 * b : ℕ) : ℝ) := by
    have hb' : (e : ℝ) * D.N ≤ b := by exact_mod_cast he
    rw [hA']
    refine sub_mem (w439130.V.v801307.w338814.w282860 (w294710 w462571 hA) ?_)
      (w439130.V.v801307.w338814.w282860 w387424 ?_)
    · push_cast; linarith
    · push_cast; linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  have hT := D.w830762 (2 * b) A' (by omega) w064461 w307406
  rw [w600512] at hT
  have w632569 : D.T A' = w187344 ^ e * D.T A - pull p (w702044 p) D.n (Sum.inl : α → α ⊕ β) Q * w187344 ^ D.n := by
    have w146387 : D.T (pull p (w702044 p) D.n (Sum.inl : α → α ⊕ β) Q) = pull p (w702044 p) D.n (Sum.inl : α → α ⊕ β) Q * w187344 ^ D.n := by
      rw [← mul_one (pull p (w702044 p) D.n (Sum.inl : α → α ⊕ β) Q), D.w194135, D.T_one, mul_one, w600512]
    rw [hA', map_sub, w146387, ← hpd, ← map_pow, D.w194135]
  have w036682 : w187344 ^ (e + D.n * (2 * b - 1)) * D.T A - w187344 ^ (D.n * (2 * b)) * pull p (w702044 p) D.n (Sum.inl : α → α ⊕ β) Q =
      w187344 ^ (D.n * (2 * b - 1)) * D.T A' := by
    have h2 : D.n * (2 * b) = D.n * (2 * b - 1) + D.n := by
      rw [← Nat.mul_succ]; congr 1; omega
    rw [w632569, h2]
    ring
  have w532567 : (w783971 p (w702044 p) D.n (2 * b) (rel p (w702044 p) D.n D.den D.num)).map D.w091450.toLinearMap ≤ D.w175660 :=
    ((D.w572395 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).2.2.2.2 (some ∘ Sum.inl) _ D.v919740 (2 * b)
      ((Option.some_injective _).comp Sum.inl_injective) fun l j _ => by
        rw [Function.comp_apply, ← D.w341184 l]).trans (w439130.w966260.w249689.w304678 w051119 _)
  have w795580 : ∀ c : ℝ, (w271546 p _ (w702044 p) 1 c).map D.w091450.toLinearMap ≤ w271546 p _ (w702044 p) 1 c := by
    rintro c _ ⟨B, hB, rfl⟩
    exact (D.w572395 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).1 1 c B (by rw [Pi.one_comp]; exact hB)
  have h1 := Submodule.mem_map_of_mem (f := D.w091450.toLinearMap) hT
  rw [Submodule.map_mul] at h1
  rw [← w036682] at h1
  have h2 := mul_le_mul' w532567 (w795580 _) h1
  rw [AlgHom.toLinearMap_apply, map_sub, map_mul, map_mul, map_pow, map_pow, ← hpd, D.w561226,
    D.w561226] at h2
  exact h2

end v999155
end w439130.w078010.w044297
