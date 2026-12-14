import P.M01148

noncomputable section
namespace w439130.w078010.w044297
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w906888
open w439130.V.v748001 (w714333)
open w357961.w080701 (w702044)

namespace v999155
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : v999155 p α β κ)

private theorem w795372 {ι : Type} (n : ℕ) (z : ι → v608917 p)
    (F : MvPolynomial ι (v608917 p)) {j : ℕ}
    (hj : j < n) :
    ev (w702044 p) (fun _ : ι => n) z ((eval₂ (WittVector.map C)
        (w317477 p (fun _ : ι => n) (w702044 p)) F).coeff j) =
      (eval z F).coeff j := by
  set e : w007973 (w702044 p) n ι →+* w702044 p := (ev (w702044 p) (fun _ : ι => n) z :
      w007973 (w702044 p) n ι →+* w702044 p) with he
  have h1 : (WittVector.truncate n).comp ((WittVector.map e).comp (WittVector.map C)) =
      (WittVector.truncate n).comp (RingHom.id (v608917 p)) := by
    ext w i
    simp [WittVector.coeff_truncate, WittVector.map_coeff, e]
  have h2 : (WittVector.truncate n) ∘ (WittVector.map e ∘ w317477 p (fun _ : ι => n) (w702044 p)) =
      (WittVector.truncate n) ∘ z := by
    funext l
    ext i
    simp only [Function.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, w317477,
        WittVector.coeff_mk, i.2, ↓reduceDIte, e]
    exact aeval_X _ _
  have h3 : WittVector.truncate n (WittVector.map e
      (eval₂ (WittVector.map C) (w317477 p (fun _ : ι => n) (w702044 p)) F)) =
      WittVector.truncate n (eval z F) := by
    rw [eval₂_comp_left, eval₂_comp_left, h1, h2]
    exact (eval₂_comp_left (WittVector.truncate n) (RingHom.id _) z F).symm
  have h4 := congrArg (fun w => TruncatedWittVector.coeff (⟨j, hj⟩ : Fin n) w) h3
  simpa [WittVector.coeff_truncate, WittVector.map_coeff, e] using h4

private theorem w435472 (x : (α ⊕ β) ⊕ Bool → v608917 p)
    (hx : ∀ i, eval x (w902689 D.den D.num D.ρ i) = 0)
    {G : w007973 (w702044 p) D.n ((α ⊕ β) ⊕ Bool)} (hG : G ∈ D.w175660) :
        ev (w702044 p) (fun _ => D.n) x G = 0 := by
  obtain ⟨m, hm, rfl⟩ := Submodule.mem_map.1 hG
  have hcomp : (ev (w702044 p) (fun _ : (α ⊕ β) ⊕ Bool => D.n) x).comp
      (ev (w702044 p) (fun _ : Option (β ⊕ κ) => D.n) D.v919740) = aeval fun _ => (0 : w702044 p) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, aeval_X]
    change ev (w702044 p) (fun _ : (α ⊕ β) ⊕ Bool => D.n) x (aeval _ (X v)) = 0
    rw [aeval_X, v999155.v919740, w795372 _ _ _ v.2, hx, WittVector.zero_coeff]
  have h0 : m.coeff 0 = 0 := by
    by_contra h
    have := ((mem_restrictSupport_iff (w702044 p)).1 hm.1) (mem_support_iff.2 h)
    simp [v957260] at this
    norm_num at this
  change ((ev (w702044 p) (fun _ : (α ⊕ β) ⊕ Bool => D.n) x).comp
    (ev (w702044 p) (fun _ : Option (β ⊕ κ) => D.n) D.v919740)) m = 0
  rw [hcomp, aeval_zero', constantCoeff_eq, h0, map_zero]

private theorem w012505 (b : ℝ) (m : ℕ) : D.v814383 b ^ m ≤ D.v814383 (m * b) := by
  induction m with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact Submodule.one_le.2 D.w913935
  | succ m ih =>
    rw [pow_succ]
    exact (mul_le_mul' ih le_rfl).trans ((D.w775845 _ _).trans
        (D.v199028 (by push_cast; linarith)))

private theorem w661627 (x : (α ⊕ β) ⊕ Bool → v608917 p) :
    ev (w702044 p) (fun _ => D.n) x (D.w799342 D.w691975) =
      (eval (fun l => x (.inl (.inl l))) D.den).coeff 0 ^ p ^ (D.n - 1) := by
  have hinj : Function.Injective fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool) :=
    fun a b h => Sum.inl_injective (Sum.inl_injective h)
  rw [v999155.w799342, (D.w572395 _ hinj).2.2.1 (w702044 p) x, v999155.w691975, map_pow, w092630,
      coe_eval₂Hom,
    MvPolynomial.algebraMap_eq]
  exact congrArg (· ^ p ^ (D.n - 1)) (w795372 D.n _ D.den D.w054410)

theorem w598938 (𝒞 : ℕ → Submodule (w702044 p) D.Field) (h𝒞 : D.w779231 𝒞)
    (w062250 : D.w576900 𝒞 D.len)
    (x : (α ⊕ β) ⊕ Bool → v608917 p) (hx : ∀ i, eval x (w902689 D.den D.num D.ρ i) = 0)
    (w225853 : w546075 p D.n (3 * D.len) D.k' x
        (w902689 D.den D.num D.ρ) D.v485645 D.w986759 D.τ D.bound) :
    (eval (fun l => x (.inl (.inl l))) D.den).coeff 0 = 0 := by
  obtain ⟨-, -, h1⟩ := h𝒞
  have w462571 := Submodule.pow_mem_pow _ h1 ((D.H + 2) ^ D.len)
  rw [one_pow, mul_pow] at w462571
  have w313712 : (1 : D.Field) ∈ (𝒞 D.len ⊔ D.v064536) ^ ((D.H + 2) ^ D.len) * D.v814383
      (D.w810337 D.len) :=
    mul_le_mul' le_rfl ((D.w012505 _ _).trans
        (D.v199028 (by exact_mod_cast D.w654737))) w462571
  have hQ := w062250 1 w313712 (D.w691975 ^ D.w657352) (by rw [map_pow, mul_one])
  have w000881 : ev (w702044 p) (fun _ => D.n) x (D.w799342 (D.w691975 ^ D.w657352)) = 0 := by
    refine Submodule.mul_induction_on (C := fun y => ev (w702044 p) (fun _ => D.n) x y = 0) hQ
      (fun a ha b _ => ?_) (fun a b ha hb => ?_)
    · have ha0 : ev (w702044 p) (fun _ => D.n) x a = 0 := by
        obtain ⟨s, hs, r, hr, rfl⟩ := Submodule.mem_sup.1 ha
        rw [map_add, w225853 s hs, D.w435472 x hx hr, add_zero]
      rw [map_mul, ha0, zero_mul]
    · rw [map_add, ha, hb, add_zero]
  rw [map_pow, map_pow, D.w661627] at w000881
  exact eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero w000881)

end v999155
end w439130.w078010.w044297
