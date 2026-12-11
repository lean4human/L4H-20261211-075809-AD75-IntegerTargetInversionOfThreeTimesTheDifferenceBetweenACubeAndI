import Target

private theorem cubic_strictMono {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) :
    3 * (x ^ 3 - x) < 3 * (y ^ 3 - y) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hx0.trans hxy
  have hsquare : 1 ≤ x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
  have hfactor : 0 < y ^ 2 + x * y + x ^ 2 - 1 := by
    linarith [sq_nonneg y, mul_pos hx0 hy0]
  nlinarith only [mul_pos (sub_pos.mpr hxy) hfactor]

/-- Ma and Zhang's integer inversion lemma for the cubic in Oudra's formula. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro M hM
  let t : ℝ := ((M : ℝ) / 3) ^ ((1 : ℝ) / 3)
  let b : ℝ := t + 1 / (3 * t)
  let m : ℤ := ⌊b⌋
  have hMReal : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hbase : 0 < (M : ℝ) / 3 := by linarith
  have ht : 0 < t := Real.rpow_pos_of_pos hbase _
  have htCube : t ^ 3 = (M : ℝ) / 3 := by
    simpa [t, one_div] using
      (Real.rpow_inv_natCast_pow (n := 3) hbase.le (by decide))
  have hb : 1 ≤ b := by
    have ht3 : 0 < 3 * t := by positivity
    have hd : 1 - t ≤ 1 / (3 * t) :=
      (le_div_iff₀ ht3).mpr (by nlinarith [sq_nonneg (t - 1 / 2)])
    dsimp [b]
    linarith
  have hm : 1 ≤ m := Int.le_floor.mpr (by simpa using hb)
  have hmReal : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmLe : (m : ℝ) ≤ b := Int.floor_le b
  have hbLt : b < (m : ℝ) + 1 := Int.lt_floor_add_one b
  have hValue : 3 * (b ^ 3 - b) = (M : ℝ) + 1 / (3 * (M : ℝ)) := by
    have hMZero : (M : ℝ) ≠ 0 := by positivity
    calc
      3 * (b ^ 3 - b) = 3 * t ^ 3 + 1 / (9 * t ^ 3) := by
        dsimp [b]
        field_simp
        ring
      _ = _ := by
        rw [htCube]
        field_simp
        ring
  have hSmall : 1 / (3 * (M : ℝ)) < 1 :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hqLe : (oudraQ m : ℝ) ≤ 3 * (b ^ 3 - b) := by
    push_cast [oudraQ]
    rcases hmLe.eq_or_lt with h | h
    · rw [h]
    · exact (cubic_strictMono hmReal h).le
  have hqLt : (3 * (b ^ 3 - b)) < (oudraQ (m + 1) : ℝ) := by
    push_cast [oudraQ]
    exact cubic_strictMono hb hbLt
  have hLower : oudraQ m ≤ (M : ℤ) := by
    have h : (oudraQ m : ℝ) < (M : ℝ) + 1 := by linarith
    have hz : oudraQ m < (M : ℤ) + 1 := by exact_mod_cast h
    omega
  have hUpper : (M : ℤ) < oudraQ (m + 1) := by
    have hPos : 0 < 1 / (3 * (M : ℝ)) := by positivity
    have h : (M : ℝ) < (oudraQ (m + 1) : ℝ) := by linarith
    exact_mod_cast h
  change IsGreatest {k : ℤ | 1 ≤ k ∧ oudraQ k ≤ (M : ℤ)} m ∧ _ ∧ _
  refine ⟨⟨⟨hm, hLower⟩, ?_⟩, hLower, hUpper⟩
  intro k hk
  by_contra! hkLarge
  have hkFirst : m + 1 ≤ k := by omega
  have hStrict {u v : ℤ} (hu : 1 ≤ u) (huv : u < v) : oudraQ u < oudraQ v := by
    have hur : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    have huvr : (u : ℝ) < (v : ℝ) := by exact_mod_cast huv
    exact_mod_cast (cubic_strictMono hur huvr)
  obtain heq | hlt := hkFirst.eq_or_lt
  · exact (not_lt_of_ge hk.2) (heq ▸ hUpper)
  · exact (not_lt_of_ge hk.2) (hUpper.trans (hStrict (by omega) hlt))
