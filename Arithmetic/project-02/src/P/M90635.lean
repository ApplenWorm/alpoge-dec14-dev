import P.M17190

namespace w439130.w705092.v262492

theorem w121862 : w155334 := by
  intro hL w858821 w222618 w123472 n X _ U V φ B s t hU hφ hB hs w473158
  obtain ⟨⟨J, hUV⟩, h, hh, w767044⟩ := w473158
  obtain ⟨hV, w648258, w433252, -⟩ := hL.change (n + 1) X U V J hU hUV
  have w536571 : V.w021741 V.α := Submodule.subset_span (hL.w998366 (n + 1) X V hV.1).2.2.2.2.2.2.1
  have w345049 : V.w021741 φ := w433252 φ hφ
  have w003712 : V.w021741 B := Submodule.subset_span (w648258 B hB)
  have hψ : V.w021741 (V.α + (s * t) • B) :=
    Submodule.add_mem _ w536571 (Submodule.smul_mem _ _ w003712)
  have hβ : V.w021741 (s • φ - V.α) := Submodule.sub_mem _ (Submodule.smul_mem _ _ w345049) w536571
  have w466425 : V.w618655 (s • φ - V.α) := ⟨1, one_pos, h, by simpa using hh, w767044⟩
  have hmono := (w858821 n X V (V.α + (s * t) • B) hV hψ).2.2.2.1 (s • φ - V.α) hβ w466425 1 zero_le_one
  have w114966 := (w123472 n X V hV).2.2 B (w648258 B hB) (s * t)
  have hTU : U.w021741 (φ + t • B) :=
    Submodule.add_mem _ hφ (Submodule.smul_mem _ _ (Submodule.subset_span hB))
  have hhom := (w858821 n X V (φ + t • B) hV (w433252 _ hTU)).2.1 s hs
  have hch := (w222618 n X U V J (φ + t • B) hU hUV hTU).1
  have heq : V.α + (s * t) • B + (1 : ℝ) • (s • φ - V.α) = s • (φ + t • B) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [heq, hhom, hch] at hmono
  have hs1 : 0 < s ^ (n + 1) := pow_pos hs _
  have hs0 : s ^ n ≠ 0 := (pow_pos hs n).ne'
  calc _ = ((V.v957260 : ℝ) + (s * t) * ((n + 1) * V.w789529 B)) / s ^ (n + 1) := by
        field_simp
        ring
    _ ≤ U.w907786 (φ + t • B) := by
        rw [div_le_iff₀ hs1]
        linarith

end w439130.w705092.v262492
