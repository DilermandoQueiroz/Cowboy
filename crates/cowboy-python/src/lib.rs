//! The Python module `cowboy._core`. Its stub is `python/cowboy/_core.pyi`.

use cowboy_core::{Error, Mask};
use pyo3::exceptions::{PyOverflowError, PyValueError};
use pyo3::prelude::*;

/// The geometric algebra Cl(p,q,r): the null axis first, then the positive and the negative ones.
#[pyclass(frozen, module = "cowboy")]
struct Algebra(cowboy_core::Algebra);

#[pymethods]
impl Algebra {
    #[new]
    #[pyo3(signature = (p, q=0, r=0))]
    fn new(
        #[pyo3(from_py_with = natural)] p: u32,
        #[pyo3(from_py_with = natural)] q: u32,
        #[pyo3(from_py_with = natural)] r: u32,
    ) -> PyResult<Self> {
        cowboy_core::Algebra::new(p as usize, q as usize, r as usize)
            .map(Self)
            .map_err(value_error)
    }

    /// The number of axes, p + q + r.
    #[getter]
    fn num_axes(&self) -> usize {
        self.0.axes()
    }

    /// The number of basis blades, which is the length of a dense multivector.
    #[getter]
    fn num_blades(&self) -> usize {
        self.0.blades()
    }

    /// The product of two basis blades, as the resulting blade and its coefficient: -1, 0 or 1.
    ///
    /// A blade is a mask: bit i set means that axis i is a factor, in ascending bit order.
    fn blade_product(
        &self,
        #[pyo3(from_py_with = natural)] a: Mask,
        #[pyo3(from_py_with = natural)] b: Mask,
    ) -> PyResult<(Mask, i8)> {
        self.0.blade_product(a, b).map_err(value_error)
    }
}

fn value_error(error: Error) -> PyErr {
    PyValueError::new_err(error.to_string())
}

/// Reads a non-negative integer. One that does not fit becomes the largest `u32`, which the core
/// rejects with its own message.
fn natural(value: &Bound<'_, PyAny>) -> PyResult<u32> {
    match value.extract::<u32>() {
        Err(error) if error.is_instance_of::<PyOverflowError>(value.py()) => {
            if value.lt(0)? {
                let message = format!("expected a non-negative integer, got {value}");
                return Err(PyValueError::new_err(message));
            }
            Ok(u32::MAX)
        }
        result => result,
    }
}

#[pymodule]
fn _core(module: &Bound<'_, PyModule>) -> PyResult<()> {
    module.add_class::<Algebra>()
}
